import Ecma.Notation.Name

/-!
# The names that browsers have

Made by `lake exe facts-check names` from MDN's `@mdn/browser-compat-data` 8.1.14 of 2026-12-17 (CC0), and from `tests/browsers/names.txt`.
Do not edit: `Facts/Check/Names.lean` says what is in it.
-/

namespace Facts.Names

open Ecma

/-- What the browsers have on a built-in object, or on what its instances inherit from, beside what ES2026 says. -/
def ofBuiltIns : List (Name × String) := [
  (n%"Atomics", "pause wake"),
  (n%"BigInt", "abs cbrt max min pow sign sqrt"),
  (n%"DataView", "BYTES_PER_ELEMENT"),
  (n%"Date", "toTemporalInstant"),
  (n%"Error", "captureStackTrace columnNumber fileName lineNumber prepareStackTrace stack stackTraceLimit"),
  (n%"FinalizationRegistry", "cleanupSome"),
  (n%"Iterator", "chunks includes join windows zip zipKeyed"),
  (n%"JSON", "toSource"),
  (n%"Math", "toSource"),
  (n%"Promise", "allKeyed allSettledKeyed isPromise"),
  (n%"Reflect", "parse"),
  (n%"RegExp", "$& $' $* $+ $1 $2 $3 $4 $5 $6 $7 $8 $9 $_ $` input lastMatch lastParen leftContext multiline rightContext"),
  (n%"Symbol", "asyncDispose dispose")]

/-- What an interface has in the browsers. -/
def ofInterfaces : List (Name × String) := [
  (n%"AbortController", "\
  AbortController abort signal "),
  (n%"AbortSignal", "\
  abort aborted any onabort reason throwIfAborted timeout "),
  (n%"AbstractRange", "\
  collapsed endContainer endOffset startContainer startOffset "),
  (n%"Attr", "\
  localName name namespaceURI ownerElement prefix specified value "),
  (n%"AudioTrack", "\
  configuration enabled id kind label language sourceBuffer "),
  (n%"AudioTrackList", "\
  getTrackById item length onaddtrack onchange onremovetrack "),
  (n%"BarProp", "\
  visible "),
  (n%"BeforeUnloadEvent", "\
  returnValue "),
  (n%"BroadcastChannel", "\
  BroadcastChannel close name onmessage onmessageerror postMessage "),
  (n%"CanvasGradient", "\
  addColorStop "),
  (n%"CanvasPattern", "\
  setTransform "),
  (n%"CanvasRenderingContext2D", "\
  arc arcTo beginPath bezierCurveTo canvas clearRect clearShadow clip closePath createConicGradient createImageData createLinearGradient createPattern \
  createRadialGradient direction drawElementImage drawFocusIfNeeded drawImage drawSystemFocusRing ellipse fill fillRect fillStyle fillText filter font fontKerning \
  fontStretch fontVariantCaps getContextAttributes getImageData getLineDash getTransform globalAlpha globalCompositeOperation imageSmoothingEnabled imageSmoothingQuality \
  isContextLost isPointInPath isPointInStroke lang letterSpacing lineCap lineDashOffset lineJoin lineTo lineWidth measureText miterLimit moveTo mozDashOffset putImageData \
  quadraticCurveTo rect reset resetTransform restore rotate roundRect save scale setFillColor setLineCap setLineDash setLineJoin setLineWidth setMiterLimit setShadow \
  setStrokeColor setTransform shadowBlur shadowColor shadowOffsetX shadowOffsetY stroke strokeRect strokeStyle strokeText textAlign textBaseline textRendering transform \
  translate webkitLineDash webkitLineDashOffset wordSpacing "),
  (n%"CharacterData", "\
  after afterHTML afterHTMLUnsafe appendData before beforeHTML beforeHTMLUnsafe data deleteData insertData length nextElementSibling previousElementSibling remove \
  replaceData replaceWith replaceWithHTML replaceWithHTMLUnsafe streamAfterHTML streamAfterHTMLUnsafe streamBeforeHTML streamBeforeHTMLUnsafe streamReplaceWithHTML \
  streamReplaceWithHTMLUnsafe substringData "),
  (n%"CloseWatcher", "\
  CloseWatcher close destroy oncancel onclose requestClose "),
  (n%"CommandEvent", "\
  CommandEvent command source "),
  (n%"Comment", "\
  Comment "),
  (n%"CustomElementRegistry", "\
  CustomElementRegistry define get getName initialize upgrade whenDefined "),
  (n%"CustomEvent", "\
  CustomEvent detail initCustomEvent "),
  (n%"CustomStateSet", "\
  add clear delete entries forEach has keys size values "),
  (n%"DOMException", "\
  ABORT_ERR DATA_CLONE_ERR DOMException DOMSTRING_SIZE_ERR HIERARCHY_REQUEST_ERR INDEX_SIZE_ERR INUSE_ATTRIBUTE_ERR INVALID_ACCESS_ERR INVALID_CHARACTER_ERR \
  INVALID_MODIFICATION_ERR INVALID_NODE_TYPE_ERR INVALID_STATE_ERR NAMESPACE_ERR NETWORK_ERR NOT_FOUND_ERR NOT_SUPPORTED_ERR NO_DATA_ALLOWED_ERR \
  NO_MODIFICATION_ALLOWED_ERR QUOTA_EXCEEDED_ERR SECURITY_ERR SYNTAX_ERR TIMEOUT_ERR TYPE_MISMATCH_ERR URL_MISMATCH_ERR VALIDATION_ERR WRONG_DOCUMENT_ERR code \
  columnNumber data filename lineNumber message name result stack "),
  (n%"DOMImplementation", "\
  createDocument createDocumentType createHTMLDocument hasFeature "),
  (n%"DOMParser", "\
  DOMParser parseFromString "),
  (n%"DOMStringList", "\
  contains item length "),
  (n%"DOMTokenList", "\
  add contains entries forEach item keys length remove replace supports toString toggle value values "),
  (n%"DataTransfer", "\
  DataTransfer addElement clearData dropEffect effectAllowed files getData items mozCursor mozSourceNode mozUserCancelled setData setDragImage types "),
  (n%"DataTransferItem", "\
  getAsFile getAsFileSystemHandle getAsString kind type webkitGetAsEntry "),
  (n%"DataTransferItemList", "\
  add clear length remove "),
  (n%"DedicatedWorkerGlobalScope", "\
  cancelAnimationFrame close name onmessage onmessageerror onrtctransform postMessage requestAnimationFrame "),
  (n%"Document", "\
  Document URL activeElement activeViewTransition adoptNode adoptedStyleSheets alinkColor all anchors append applets ariaNotify bgColor body browsingTopics captureEvents \
  caretPositionFromPoint caretRangeFromPoint characterSet charset childElementCount children clear close compatMode contentType convertPointFromNode convertQuadFromNode \
  convertRectFromNode cookie createAttribute createAttributeNS createCDATASection createComment createDocumentFragment createElement createElementNS createEvent \
  createExpression createNSResolver createNodeIterator createProcessingInstruction createRange createTextNode createTouch createTouchList createTreeWalker currentScript \
  customElementRegistry defaultView designMode dir doctype documentElement documentURI domain elementFromPoint elementsFromPoint embeds enableStyleSheetsForSet evaluate \
  execCommand exitFullscreen exitPictureInPicture exitPointerLock featurePolicy fgColor firstElementChild fonts forms fragmentDirective fullscreen fullscreenElement \
  fullscreenEnabled getAnimations getBoxQuads getCSSCanvasContext getElementById getElementsByClassName getElementsByName getElementsByTagName getElementsByTagNameNS \
  getSelection hasFocus hasPrivateToken hasRedemptionRecord hasStorageAccess hasUnpartitionedCookieAccess head hidden images implementation importNode inputEncoding \
  lastElementChild lastModified lastStyleSheetSet linkColor links location moveBefore mozCancelFullScreen mozFullScreen mozFullScreenElement mozFullScreenEnabled \
  mozSetImageElement onDOMActivate onDOMContentLoaded onDOMMouseScroll onMozMousePixelScroll onabort onafterprint onanimationcancel onanimationend onanimationiteration \
  onanimationstart onappinstalled onauxclick onbeforecopy onbeforecut onbeforeinput onbeforeinstallprompt onbeforematch onbeforepaste onbeforeprint onbeforetoggle \
  onbeforeunload onbeforexrselect onbeginEvent onblur oncancel oncanplay oncanplaythrough onchange onclick onclose oncommand oncompositionend oncompositionstart \
  oncompositionupdate oncontentvisibilityautostatechange oncontextlost oncontextmenu oncontextrestored oncopy oncuechange oncut ondblclick ondevicemotion \
  ondeviceorientation ondeviceorientationabsolute ondrag ondragend ondragenter ondragexit ondragleave ondragover ondragstart ondrop ondurationchange \
  onelementgeometryupdate onemptied onencrypted onendEvent onended onenterpictureinpicture onerror onfocus onfocusin onfocusout onformdata onfreeze onfullscreenchange \
  onfullscreenerror ongamepadconnected ongamepaddisconnected ongesturechange ongestureend ongesturestart ongotpointercapture onhashchange oninput oninstallresult \
  oninterest oninvalid onkeydown onkeypress onkeyup onlanguagechange onleavepictureinpicture onload onloadeddata onloadedmetadata onloadstart onlocation onloseinterest \
  onlostpointercapture onmessage onmessageerror onmousedown onmouseenter onmouseleave onmousemove onmouseout onmouseover onmouseup onmousewheel onmozfullscreenchange \
  onmozfullscreenerror onoffline ononline onorientationchange onpagehide onpagereveal onpageshow onpageswap onpaint onpaste onpause onplay onplaying onpointercancel \
  onpointerdown onpointerenter onpointerleave onpointerlockchange onpointerlockerror onpointermove onpointerout onpointerover onpointerrawupdate onpointerup onpopstate \
  onprerenderingchange onprogress onpromptaction onpromptdismiss onratechange onreadystatechange onrejectionhandled onrepeatEvent onreset onresize onresume onscroll \
  onscrollend onscrollsnapchange onscrollsnapchanging onsearch onsecuritypolicyviolation onseeked onseeking onselect onselectionchange onselectstart onslotchange \
  onstalled onstorage onstream onsubmit onsuspend ontimeupdate ontoggle ontouchcancel ontouchend ontouchforcechange ontouchmove ontouchstart ontrack ontransitioncancel \
  ontransitionend ontransitionrun ontransitionstart onunhandledrejection onunload onvalidationstatuschange onvisibilitychange onvolumechange onvrdisplayactivate \
  onvrdisplayconnect onvrdisplaydeactivate onvrdisplaydisconnect onvrdisplaypresentchange onwaiting onwaitingforkey onwebglcontextcreationerror onwebglcontextlost \
  onwebglcontextrestored onwebkitanimationend onwebkitanimationiteration onwebkitanimationstart onwebkitfullscreenchange onwebkitfullscreenerror onwebkitmouseforcechanged \
  onwebkitmouseforcedown onwebkitmouseforceup onwebkitmouseforcewillbegin onwebkittransitionend onwheel open parseHTML parseHTMLUnsafe pictureInPictureElement \
  pictureInPictureEnabled plugins pointerLockElement preferredStyleSheetSet prepend prerendering queryCommandEnabled queryCommandIndeterm queryCommandState \
  queryCommandSupported queryCommandValue querySelector querySelectorAll readyState referrer releaseCapture releaseEvents replaceChildren requestStorageAccess \
  requestStorageAccessFor rootElement scripts scrollingElement selectedStyleSheetSet startViewTransition styleSheetSets styleSheets timeline title visibilityState \
  vlinkColor wasDiscarded webkitCancelFullScreen webkitCurrentFullScreenElement webkitExitFullscreen webkitExitPointerLock webkitFullScreenKeyboardInputAllowed \
  webkitFullscreenElement webkitFullscreenEnabled webkitHidden webkitIsFullScreen webkitVisibilityState write writeln xmlEncoding xmlStandalone xmlVersion "),
  (n%"DocumentFragment", "\
  DocumentFragment append childElementCount children firstElementChild getElementById lastElementChild moveBefore prepend querySelector querySelectorAll replaceChildren "),
  (n%"DocumentType", "\
  after before name publicId remove replaceWith systemId "),
  (n%"DragEvent", "\
  DragEvent dataTransfer initDragEvent "),
  (n%"Element", "\
  activeViewTransition after afterHTML afterHTMLUnsafe animate append appendHTML appendHTMLUnsafe ariaActionsElements ariaActiveDescendantElement ariaAtomic \
  ariaAutoComplete ariaBrailleLabel ariaBrailleRoleDescription ariaBusy ariaChecked ariaColCount ariaColIndex ariaColIndexText ariaColSpan ariaControlsElements \
  ariaCurrent ariaDescribedByElements ariaDescription ariaDetailsElements ariaDisabled ariaErrorMessageElements ariaExpanded ariaFlowToElements ariaHasPopup ariaHidden \
  ariaInvalid ariaKeyShortcuts ariaLabel ariaLabelledByElements ariaLevel ariaLive ariaModal ariaMultiLine ariaMultiSelectable ariaNotify ariaOrientation ariaOwnsElements \
  ariaPlaceholder ariaPosInSet ariaPressed ariaReadOnly ariaRelevant ariaRequired ariaRoleDescription ariaRowCount ariaRowIndex ariaRowIndexText ariaRowSpan ariaSelected \
  ariaSetSize ariaSort ariaValueMax ariaValueMin ariaValueNow ariaValueText assignedSlot attachShadow attributes before beforeHTML beforeHTMLUnsafe checkVisibility \
  childElementCount children classList className clientHeight clientLeft clientTop clientWidth closest computedStyleMap convertPointFromNode convertQuadFromNode \
  convertRectFromNode currentCSSZoom customElementRegistry elementTiming firstElementChild getAnimations getAttribute getAttributeNS getAttributeNames getAttributeNode \
  getAttributeNodeNS getBoundingClientRect getBoxQuads getClientRects getElementsByClassName getElementsByTagName getElementsByTagNameNS getHTML hasAttribute \
  hasAttributeNS hasAttributes hasPointerCapture id innerHTML insertAdjacentElement insertAdjacentHTML insertAdjacentText lastElementChild localName matches moveBefore \
  mozMatchesSelector mozRequestFullScreen namespaceURI nextElementSibling onDOMActivate onDOMMouseScroll onMozMousePixelScroll onanimationcancel onanimationend \
  onanimationiteration onanimationstart onauxclick onbeforecopy onbeforecut onbeforeinput onbeforeload onbeforematch onbeforepaste onbeforexrselect onblur onclick \
  oncompositionend oncompositionstart oncompositionupdate oncontentvisibilityautostatechange oncontextmenu oncopy oncut ondblclick onfocus onfocusin onfocusout \
  onfullscreenchange onfullscreenerror ongesturechange ongestureend ongesturestart ongotpointercapture oninput onkeydown onkeypress onkeyup onlostpointercapture \
  onmousedown onmouseenter onmouseleave onmousemove onmouseout onmouseover onmouseup onmousewheel onpaste onpointercancel onpointerdown onpointerenter onpointerleave \
  onpointermove onpointerout onpointerover onpointerrawupdate onpointerup onscroll onscrollend onscrollsnapchange onscrollsnapchanging onsearch onsecuritypolicyviolation \
  ontouchcancel ontouchend ontouchmove ontouchstart ontransitioncancel ontransitionend ontransitionrun ontransitionstart onwebkitfullscreenchange onwebkitfullscreenerror \
  onwebkitmouseforcechanged onwebkitmouseforcedown onwebkitmouseforceup onwebkitmouseforcewillbegin onwheel outerHTML part prefix prepend prependHTML prependHTMLUnsafe \
  previousElementSibling pseudo querySelector querySelectorAll releaseCapture releasePointerCapture remove removeAttribute removeAttributeNS removeAttributeNode \
  replaceChildren replaceWith replaceWithHTML replaceWithHTMLUnsafe requestFullscreen requestPointerLock role scroll scrollBy scrollHeight scrollIntoView \
  scrollIntoViewIfNeeded scrollLeft scrollLeftMax scrollTo scrollTop scrollTopMax scrollWidth setAttribute setAttributeNS setAttributeNode setAttributeNodeNS setCapture \
  setHTML setHTMLUnsafe setPointerCapture shadowRoot slot startViewTransition streamAfterHTML streamAfterHTMLUnsafe streamAppendHTML streamAppendHTMLUnsafe \
  streamBeforeHTML streamBeforeHTMLUnsafe streamHTML streamHTMLUnsafe streamPrependHTML streamPrependHTMLUnsafe streamReplaceWithHTML streamReplaceWithHTMLUnsafe tagName \
  toggleAttribute webkitMatchesSelector webkitRequestFullScreen webkitRequestFullscreen "),
  (n%"ElementInternals", "\
  ariaActionsElements ariaActiveDescendantElement ariaAtomic ariaAutoComplete ariaBrailleLabel ariaBrailleRoleDescription ariaBusy ariaChecked ariaColCount ariaColIndex \
  ariaColIndexText ariaColSpan ariaControlsElements ariaCurrent ariaDescribedByElements ariaDescription ariaDetailsElements ariaDisabled ariaErrorMessageElements \
  ariaExpanded ariaFlowToElements ariaHasPopup ariaHidden ariaInvalid ariaKeyShortcuts ariaLabel ariaLabelledByElements ariaLevel ariaLive ariaModal ariaMultiLine \
  ariaMultiSelectable ariaOrientation ariaOwnsElements ariaPlaceholder ariaPosInSet ariaPressed ariaReadOnly ariaRelevant ariaRequired ariaRoleDescription ariaRowCount \
  ariaRowIndex ariaRowIndexText ariaRowSpan ariaSelected ariaSetSize ariaSort ariaValueMax ariaValueMin ariaValueNow ariaValueText checkValidity form labels \
  reportValidity role setFormValue setValidity shadowRoot states validationMessage validity willValidate "),
  (n%"ErrorEvent", "\
  ErrorEvent colno error filename lineno message "),
  (n%"Event", "\
  ALT_MASK AT_TARGET BUBBLING_PHASE CAPTURING_PHASE CONTROL_MASK Event META_MASK NONE SHIFT_MASK bubbles cancelBubble cancelable composed composedPath currentTarget \
  defaultPrevented eventPhase explicitOriginalTarget initEvent isTrusted originalTarget preventDefault returnValue srcElement stopImmediatePropagation stopPropagation \
  target timeStamp type "),
  (n%"EventListener", "\
  handleEvent "),
  (n%"EventSource", "\
  CLOSED CONNECTING EventSource OPEN close onerror onmessage onopen readyState url withCredentials "),
  (n%"EventTarget", "\
  EventTarget addEventListener dispatchEvent removeEventListener when "),
  (n%"External", "\
  AddSearchProvider IsSearchProviderInstalled "),
  (n%"FormDataEvent", "\
  FormDataEvent formData "),
  (n%"HTMLAllCollection", "\
  item length namedItem "),
  (n%"HTMLAnchorElement", "\
  HTMLAnchorElement attributionDestination attributionSourceId attributionSrc charset coords download hash host hostname href hrefTranslate hreflang interestForElement \
  name origin password pathname ping port protocol referrerPolicy rel relList rev search shape target text toString type username "),
  (n%"HTMLAreaElement", "\
  HTMLAreaElement alt attributionSrc coords download hash host hostname href hreflang interestForElement noHref origin password pathname ping port protocol referrerPolicy \
  rel relList search shape target toString type username "),
  (n%"HTMLAudioElement", "\
  Audio HTMLAudioElement "),
  (n%"HTMLBRElement", "\
  HTMLBRElement clear "),
  (n%"HTMLBaseElement", "\
  HTMLBaseElement href target "),
  (n%"HTMLBodyElement", "\
  HTMLBodyElement aLink background bgColor link onDOMActivate onDOMMouseScroll onMozMousePixelScroll onabort onafterprint onanimationcancel onanimationend \
  onanimationiteration onanimationstart onappinstalled onauxclick onbeforeinput onbeforeinstallprompt onbeforematch onbeforeprint onbeforetoggle onbeforeunload \
  onbeforexrselect onbeginEvent onblur oncancel oncanplay oncanplaythrough onchange onclick onclose oncommand oncompositionend oncompositionstart oncompositionupdate \
  oncontentvisibilityautostatechange oncontextlost oncontextmenu oncontextrestored oncopy oncuechange oncut ondblclick ondevicemotion ondeviceorientation \
  ondeviceorientationabsolute ondrag ondragend ondragenter ondragexit ondragleave ondragover ondragstart ondrop ondurationchange onelementgeometryupdate onemptied \
  onencrypted onendEvent onended onenterpictureinpicture onerror onfocus onfocusin onfocusout onformdata onfullscreenchange onfullscreenerror ongamepadconnected \
  ongamepaddisconnected ongesturechange ongestureend ongesturestart ongotpointercapture onhashchange oninput oninstallresult oninterest oninvalid onkeydown onkeypress \
  onkeyup onlanguagechange onleavepictureinpicture onload onloadeddata onloadedmetadata onloadstart onlocation onloseinterest onlostpointercapture onmessage \
  onmessageerror onmousedown onmouseenter onmouseleave onmousemove onmouseout onmouseover onmouseup onmousewheel onoffline ononline onorientationchange onpagehide \
  onpagereveal onpageshow onpageswap onpaint onpaste onpause onplay onplaying onpointercancel onpointerdown onpointerenter onpointerleave onpointermove onpointerout \
  onpointerover onpointerrawupdate onpointerup onpopstate onprogress onpromptaction onpromptdismiss onratechange onrejectionhandled onrepeatEvent onreset onresize \
  onscroll onscrollend onscrollsnapchange onscrollsnapchanging onsearch onsecuritypolicyviolation onseeked onseeking onselect onselectionchange onslotchange onstalled \
  onstorage onstream onsubmit onsuspend ontimeupdate ontoggle ontouchcancel ontouchend ontouchmove ontouchstart ontrack ontransitioncancel ontransitionend ontransitionrun \
  ontransitionstart onunhandledrejection onunload onvalidationstatuschange onvolumechange onvrdisplayactivate onvrdisplayconnect onvrdisplaydeactivate \
  onvrdisplaydisconnect onvrdisplaypresentchange onwaiting onwaitingforkey onwebglcontextcreationerror onwebglcontextlost onwebglcontextrestored onwebkitmouseforcechanged \
  onwebkitmouseforcedown onwebkitmouseforceup onwebkitmouseforcewillbegin onwheel text vLink "),
  (n%"HTMLButtonElement", "\
  HTMLButtonElement checkValidity command commandForElement disabled form formAction formEnctype formMethod formNoValidate formTarget interestForElement labels name \
  popoverTargetAction popoverTargetElement reportValidity setCustomValidity type validationMessage validity value willValidate "),
  (n%"HTMLCanvasElement", "\
  HTMLCanvasElement captureElementImage captureStream clearElementGeometry content getContext getElementImageDefaultSize getElementTransform height mozOpaque \
  mozPrintCallback oncontextlost oncontextrestored onelementgeometryupdate onpaint onwebglcontextcreationerror onwebglcontextlost onwebglcontextrestored requestPaint \
  toBlob toDataURL transferControlToOffscreen updateElementGeometry width "),
  (n%"HTMLCollection", "\
  item length namedItem "),
  (n%"HTMLDListElement", "\
  HTMLDListElement compact "),
  (n%"HTMLDataElement", "\
  HTMLDataElement value "),
  (n%"HTMLDataListElement", "\
  HTMLDataListElement options "),
  (n%"HTMLDetailsElement", "\
  HTMLDetailsElement name open "),
  (n%"HTMLDialogElement", "\
  HTMLDialogElement close closedBy oncancel onclose open requestClose returnValue show showModal "),
  (n%"HTMLDirectoryElement", "\
  HTMLDirectoryElement compact "),
  (n%"HTMLDivElement", "\
  HTMLDivElement align "),
  (n%"HTMLElement", "\
  HTMLElement accessKey accessKeyLabel anchorElement attachInternals attributeStyleMap autocapitalize autocorrect autofocus blur click containerTiming \
  containerTimingIgnore contentEditable cue cuebackground dataset dir draggable editContext enterKeyHint focus focusGroup focusGroupStart headingOffset headingReset \
  hidden hidePopover htmlCustomElementRegistry inert innerText inputMode isContentEditable lang nonce offsetHeight offsetLeft offsetParent offsetTop offsetWidth \
  onDOMActivate onDOMMouseScroll onMozMousePixelScroll onabort onafterprint onanimationcancel onanimationend onanimationiteration onanimationstart onappinstalled \
  onauxclick onbeforecopy onbeforecut onbeforeinput onbeforeinstallprompt onbeforematch onbeforepaste onbeforeprint onbeforetoggle onbeforeunload onbeforexrselect \
  onbeginEvent onblur oncancel oncanplay oncanplaythrough onchange onclick onclose oncommand oncompositionend oncompositionstart oncompositionupdate \
  oncontentvisibilityautostatechange oncontextlost oncontextmenu oncontextrestored oncopy oncuechange oncut ondblclick ondevicemotion ondeviceorientation \
  ondeviceorientationabsolute ondrag ondragend ondragenter ondragexit ondragleave ondragover ondragstart ondrop ondurationchange onelementgeometryupdate onemptied \
  onencrypted onendEvent onended onenterpictureinpicture onerror onfocus onfocusin onfocusout onformdata onfullscreenchange onfullscreenerror ongamepadconnected \
  ongamepaddisconnected ongesturechange ongestureend ongesturestart ongotpointercapture onhashchange oninput oninstallresult oninterest oninvalid onkeydown onkeypress \
  onkeyup onlanguagechange onleavepictureinpicture onload onloadeddata onloadedmetadata onloadstart onlocation onloseinterest onlostpointercapture onmessage \
  onmessageerror onmousedown onmouseenter onmouseleave onmousemove onmouseout onmouseover onmouseup onmousewheel onmozfullscreenchange onmozfullscreenerror onoffline \
  ononline onorientationchange onpagehide onpagereveal onpageshow onpageswap onpaint onpaste onpause onplay onplaying onpointercancel onpointerdown onpointerenter \
  onpointerleave onpointermove onpointerout onpointerover onpointerrawupdate onpointerup onpopstate onprogress onpromptaction onpromptdismiss onratechange \
  onrejectionhandled onrepeatEvent onreset onresize onscroll onscrollend onscrollsnapchange onscrollsnapchanging onsearch onsecuritypolicyviolation onseeked onseeking \
  onselect onselectionchange onselectstart onslotchange onstalled onstorage onstream onsubmit onsuspend ontimeupdate ontoggle ontouchcancel ontouchend ontouchforcechange \
  ontouchmove ontouchstart ontrack ontransitioncancel ontransitionend ontransitionrun ontransitionstart onunhandledrejection onunload onvalidationstatuschange \
  onvolumechange onvrdisplayactivate onvrdisplayconnect onvrdisplaydeactivate onvrdisplaydisconnect onvrdisplaypresentchange onwaiting onwaitingforkey \
  onwebglcontextcreationerror onwebglcontextlost onwebglcontextrestored onwebkitanimationend onwebkitanimationiteration onwebkitanimationstart onwebkitmouseforcechanged \
  onwebkitmouseforcedown onwebkitmouseforceup onwebkitmouseforcewillbegin onwebkittransitionend onwheel outerText popover scrollParent showPopover spellcheck style \
  tabIndex title togglePopover translate virtualKeyboardPolicy webkitdropzone writingSuggestions "),
  (n%"HTMLEmbedElement", "\
  HTMLEmbedElement align getSVGDocument height name src type width "),
  (n%"HTMLFieldSetElement", "\
  HTMLFieldSetElement checkValidity disabled elements form name reportValidity setCustomValidity type validationMessage validity willValidate "),
  (n%"HTMLFontElement", "\
  HTMLFontElement color face size "),
  (n%"HTMLFormControlsCollection", "\
  namedItem "),
  (n%"HTMLFormElement", "\
  HTMLFormElement acceptCharset action autocomplete checkValidity elements encoding enctype length method name noValidate onformdata onreset onsubmit rel relList \
  reportValidity requestSubmit reset submit target "),
  (n%"HTMLFrameElement", "\
  HTMLFrameElement contentDocument contentWindow frameBorder longDesc marginHeight marginWidth name noResize scrolling src "),
  (n%"HTMLFrameSetElement", "\
  HTMLFrameSetElement cols onDOMActivate onDOMMouseScroll onMozMousePixelScroll onabort onafterprint onanimationcancel onanimationend onanimationiteration \
  onanimationstart onappinstalled onauxclick onbeforeinput onbeforeinstallprompt onbeforematch onbeforeprint onbeforetoggle onbeforeunload onbeforexrselect onbeginEvent \
  onblur oncancel oncanplay oncanplaythrough onchange onclick onclose oncommand oncompositionend oncompositionstart oncompositionupdate oncontentvisibilityautostatechange \
  oncontextlost oncontextmenu oncontextrestored oncopy oncuechange oncut ondblclick ondevicemotion ondeviceorientation ondeviceorientationabsolute ondrag ondragend \
  ondragenter ondragexit ondragleave ondragover ondragstart ondrop ondurationchange onelementgeometryupdate onemptied onencrypted onendEvent onended \
  onenterpictureinpicture onerror onfocus onfocusin onfocusout onformdata onfullscreenchange onfullscreenerror ongamepadconnected ongamepaddisconnected ongesturechange \
  ongestureend ongesturestart ongotpointercapture onhashchange oninput oninstallresult oninterest oninvalid onkeydown onkeypress onkeyup onlanguagechange \
  onleavepictureinpicture onload onloadeddata onloadedmetadata onloadstart onlocation onloseinterest onlostpointercapture onmessage onmessageerror onmousedown \
  onmouseenter onmouseleave onmousemove onmouseout onmouseover onmouseup onmousewheel onoffline ononline onorientationchange onpagehide onpagereveal onpageshow onpageswap \
  onpaint onpaste onpause onplay onplaying onpointercancel onpointerdown onpointerenter onpointerleave onpointermove onpointerout onpointerover onpointerrawupdate \
  onpointerup onpopstate onprogress onpromptaction onpromptdismiss onratechange onrejectionhandled onrepeatEvent onreset onresize onscroll onscrollend onscrollsnapchange \
  onscrollsnapchanging onsearch onsecuritypolicyviolation onseeked onseeking onselect onselectionchange onslotchange onstalled onstorage onstream onsubmit onsuspend \
  ontimeupdate ontoggle ontouchcancel ontouchend ontouchmove ontouchstart ontrack ontransitioncancel ontransitionend ontransitionrun ontransitionstart \
  onunhandledrejection onunload onvalidationstatuschange onvolumechange onvrdisplayactivate onvrdisplayconnect onvrdisplaydeactivate onvrdisplaydisconnect \
  onvrdisplaypresentchange onwaiting onwaitingforkey onwebglcontextcreationerror onwebglcontextlost onwebglcontextrestored onwebkitmouseforcechanged \
  onwebkitmouseforcedown onwebkitmouseforceup onwebkitmouseforcewillbegin onwheel rows "),
  (n%"HTMLHRElement", "\
  HTMLHRElement align color noShade size width "),
  (n%"HTMLHeadElement", "\
  HTMLHeadElement "),
  (n%"HTMLHeadingElement", "\
  HTMLHeadingElement align "),
  (n%"HTMLHtmlElement", "\
  HTMLHtmlElement version "),
  (n%"HTMLIFrameElement", "\
  HTMLIFrameElement adAuctionHeaders align allow allowFullscreen allowPaymentRequest browsingTopics connectionAllowlist contentDocument contentWindow credentialless csp \
  featurePolicy frameBorder getSVGDocument height loading longDesc marginHeight marginWidth name privateToken referrerPolicy sandbox scrolling sharedStorageWritable src \
  srcdoc width "),
  (n%"HTMLImageElement", "\
  HTMLImageElement Image align alt attributionSrc border complete controls crossOrigin currentSrc decode decoding fetchPriority height hspace isMap loading longDesc \
  lowsrc name naturalHeight naturalWidth referrerPolicy sharedStorageWritable sizes src srcset useMap vspace width x y "),
  (n%"HTMLInputElement", "\
  HTMLInputElement accept align alpha alt autocomplete capture checkValidity checked colorSpace createValueRange defaultChecked defaultValue dirName disabled files form \
  formAction formEnctype formMethod formNoValidate formTarget height incremental indeterminate labels list max maxLength min minLength multiple name oncancel oninvalid \
  onsearch onselect onselectionchange pattern placeholder popoverTargetAction popoverTargetElement readOnly reportValidity required select selectionDirection selectionEnd \
  selectionStart setCustomValidity setRangeText setSelectionRange showPicker size src step stepDown stepUp switch textLength type useMap validationMessage validity value \
  valueAsDate valueAsNumber webkitEntries webkitdirectory width willValidate "),
  (n%"HTMLLIElement", "\
  HTMLLIElement type value "),
  (n%"HTMLLabelElement", "\
  HTMLLabelElement control form htmlFor "),
  (n%"HTMLLegendElement", "\
  HTMLLegendElement align form "),
  (n%"HTMLLinkElement", "\
  HTMLLinkElement as blocking charset crossOrigin disabled fetchPriority href hreflang imageSizes imageSrcset integrity media referrerPolicy rel relList rev sheet sizes \
  target type "),
  (n%"HTMLMapElement", "\
  HTMLMapElement areas name "),
  (n%"HTMLMarqueeElement", "\
  HTMLMarqueeElement behavior bgColor direction height hspace loop scrollAmount scrollDelay start stop trueSpeed vspace width "),
  (n%"HTMLMediaElement", "\
  HAVE_CURRENT_DATA HAVE_ENOUGH_DATA HAVE_FUTURE_DATA HAVE_METADATA HAVE_NOTHING NETWORK_EMPTY NETWORK_IDLE NETWORK_LOADING NETWORK_NO_SOURCE addTextTrack audioTracks \
  autoplay buffered canPlayType captureStream controller controls controlsList crossOrigin currentSrc currentTime defaultMuted defaultPlaybackRate disableRemotePlayback \
  duration ended error fastSeek getStartDate getVideoPlaybackQuality load loading loop mediaGroup mediaKeys mozAudioCaptured mozCaptureStream mozCaptureStreamUntilEnded \
  mozFragmentEnd mozGetMetadata muted networkState onabort oncanplay oncanplaythrough ondurationchange onemptied onencrypted onended onerror onloadeddata onloadedmetadata \
  onloadstart onpause onplay onplaying onprogress onratechange onseeked onseeking onstalled onsuspend ontimeupdate onvolumechange onwaiting onwaitingforkey pause paused \
  play playbackRate played preload preservesPitch readyState remote removeTextTrack seekable seeking setMediaKeys setSinkId sinkId src srcObject textTracks videoTracks \
  volume webkitAddTextTrack webkitAudioDecodedByteCount webkitPreservesPitch webkitVideoDecodedByteCount "),
  (n%"HTMLMenuElement", "\
  HTMLMenuElement compact "),
  (n%"HTMLMetaElement", "\
  HTMLMetaElement content httpEquiv media name scheme "),
  (n%"HTMLMeterElement", "\
  HTMLMeterElement high labels low max min optimum value "),
  (n%"HTMLModElement", "\
  HTMLModElement cite dateTime "),
  (n%"HTMLOListElement", "\
  HTMLOListElement compact reversed start type "),
  (n%"HTMLObjectElement", "\
  HTMLObjectElement align archive border checkValidity code codeBase codeType contentDocument contentWindow data declare form getSVGDocument height hspace name \
  reportValidity setCustomValidity standby type useMap validationMessage validity vspace width willValidate "),
  (n%"HTMLOptGroupElement", "\
  HTMLOptGroupElement disabled label "),
  (n%"HTMLOptionElement", "\
  HTMLOptionElement Option defaultSelected disabled form index label selected text value "),
  (n%"HTMLOptionsCollection", "\
  add length remove selectedIndex "),
  (n%"HTMLOutputElement", "\
  HTMLOutputElement checkValidity defaultValue form htmlFor labels name reportValidity setCustomValidity type validationMessage validity value willValidate "),
  (n%"HTMLParagraphElement", "\
  HTMLParagraphElement align "),
  (n%"HTMLParamElement", "\
  HTMLParamElement name type value valueType "),
  (n%"HTMLPictureElement", "\
  HTMLPictureElement "),
  (n%"HTMLPreElement", "\
  HTMLPreElement width "),
  (n%"HTMLProgressElement", "\
  HTMLProgressElement labels max position value "),
  (n%"HTMLQuoteElement", "\
  HTMLQuoteElement cite "),
  (n%"HTMLScriptElement", "\
  HTMLScriptElement async attributionSrc blocking charset crossOrigin defer event fetchPriority htmlFor innerText integrity noModule referrerPolicy src supports text \
  textContent type "),
  (n%"HTMLSelectElement", "\
  HTMLSelectElement add autocomplete checkValidity disabled form item labels length multiple name namedItem options remove reportValidity required selectedIndex \
  selectedOptions setCustomValidity showPicker size type validationMessage validity value willValidate "),
  (n%"HTMLSelectedContentElement", "\
  HTMLSelectedContentElement "),
  (n%"HTMLSlotElement", "\
  HTMLSlotElement assign assignedElements assignedNodes name onslotchange "),
  (n%"HTMLSourceElement", "\
  HTMLSourceElement height media sizes src srcset type width "),
  (n%"HTMLSpanElement", "\
  HTMLSpanElement "),
  (n%"HTMLStyleElement", "\
  HTMLStyleElement blocking disabled media sheet type "),
  (n%"HTMLTableCaptionElement", "\
  HTMLTableCaptionElement align "),
  (n%"HTMLTableCellElement", "\
  HTMLTableCellElement abbr align axis bgColor cellIndex ch chOff colSpan headers height noWrap rowSpan scope vAlign width "),
  (n%"HTMLTableColElement", "\
  HTMLTableColElement align ch chOff span vAlign width "),
  (n%"HTMLTableElement", "\
  HTMLTableElement align bgColor border caption cellPadding cellSpacing createCaption createTBody createTFoot createTHead deleteCaption deleteRow deleteTFoot deleteTHead \
  frame insertRow rows rules summary tBodies tFoot tHead width "),
  (n%"HTMLTableRowElement", "\
  HTMLTableRowElement align bgColor cells ch chOff deleteCell insertCell rowIndex sectionRowIndex vAlign "),
  (n%"HTMLTableSectionElement", "\
  HTMLTableSectionElement align ch chOff deleteRow insertRow rows vAlign "),
  (n%"HTMLTemplateElement", "\
  HTMLTemplateElement content htmlFor shadowRootClonable shadowRootCustomElementRegistry shadowRootDelegatesFocus shadowRootMode shadowRootReferenceTarget \
  shadowRootSerializable shadowRootSlotAssignment "),
  (n%"HTMLTextAreaElement", "\
  HTMLTextAreaElement autocomplete checkValidity cols createValueRange defaultValue dirName disabled form labels maxLength minLength name onselect onselectionchange \
  placeholder readOnly reportValidity required rows select selectionDirection selectionEnd selectionStart setCustomValidity setRangeText setSelectionRange textLength type \
  validationMessage validity value willValidate wrap "),
  (n%"HTMLTimeElement", "\
  HTMLTimeElement dateTime "),
  (n%"HTMLTitleElement", "\
  HTMLTitleElement text "),
  (n%"HTMLTrackElement", "\
  ERROR HTMLTrackElement LOADED LOADING NONE default kind label oncuechange readyState src srclang track "),
  (n%"HTMLUListElement", "\
  HTMLUListElement compact type "),
  (n%"HTMLVideoElement", "\
  HTMLVideoElement cancelVideoFrameCallback defaultFieldOfView defaultPitch defaultYaw disablePictureInPicture fieldOfView getVideoPlaybackQuality height mozDecodedFrames \
  mozFrameDelay mozHasAudio mozPaintedFrames mozParsedFrames mozPresentedFrames oncameramoved onenterpictureinpicture onleavepictureinpicture onresize pitch playsInline \
  poster projection requestPictureInPicture requestVideoFrameCallback videoHeight videoWidth webkitDecodedFrameCount webkitDisplayingFullscreen webkitDroppedFrameCount \
  webkitEnterFullScreen webkitEnterFullscreen webkitExitFullScreen webkitExitFullscreen webkitSupportsFullscreen width yaw "),
  (n%"HashChangeEvent", "\
  HashChangeEvent newURL oldURL "),
  (n%"History", "\
  back forward go length pushState replaceState scrollRestoration state "),
  (n%"ImageBitmap", "\
  close height width "),
  (n%"ImageBitmapRenderingContext", "\
  canvas transferFromImageBitmap transferImageBitmap "),
  (n%"ImageData", "\
  ImageData colorSpace data height pixelFormat width "),
  (n%"Location", "\
  ancestorOrigins assign hash host hostname href origin pathname port protocol reload replace search toString "),
  (n%"MediaError", "\
  MEDIA_ERR_ABORTED MEDIA_ERR_DECODE MEDIA_ERR_NETWORK MEDIA_ERR_SRC_NOT_SUPPORTED code message "),
  (n%"MessageChannel", "\
  MessageChannel port1 port2 "),
  (n%"MessageEvent", "\
  MessageEvent data initMessageEvent lastEventId origin ports source userActivation "),
  (n%"MessagePort", "\
  close onclose onmessage onmessageerror postMessage start "),
  (n%"MimeType", "\
  description enabledPlugin suffixes type "),
  (n%"MimeTypeArray", "\
  item length namedItem "),
  (n%"MouseEvent", "\
  MOZ_SOURCE_CURSOR MOZ_SOURCE_ERASER MOZ_SOURCE_KEYBOARD MOZ_SOURCE_MOUSE MOZ_SOURCE_PEN MOZ_SOURCE_TOUCH MOZ_SOURCE_UNKNOWN MouseEvent WEBKIT_FORCE_AT_FORCE_MOUSE_DOWN \
  WEBKIT_FORCE_AT_MOUSE_DOWN altKey button buttons clientX clientY ctrlKey fromElement getModifierState initMouseEvent initNSMouseEvent layerX layerY metaKey movementX \
  movementY mozInputSource mozPressure offsetX offsetY pageX pageY relatedTarget screenX screenY shiftKey toElement webkitForce x y "),
  (n%"MutationObserver", "\
  MutationObserver WebKitMutationObserver disconnect observe takeRecords "),
  (n%"MutationRecord", "\
  addedNodes attributeName attributeNamespace nextSibling oldValue previousSibling removedNodes target type "),
  (n%"NamedNodeMap", "\
  getNamedItem getNamedItemNS item length removeNamedItem removeNamedItemNS setNamedItem setNamedItemNS "),
  (n%"NavigateEvent", "\
  NavigateEvent canIntercept canTransition destination downloadRequest formData hasUAVisualTransition hashChange info intercept navigationType scroll signal sourceElement \
  userInitiated "),
  (n%"Navigation", "\
  activation back canGoBack canGoForward currentEntry entries forward navigate oncurrententrychange onnavigate onnavigateerror onnavigatesuccess reload transition \
  traverseTo updateCurrentEntry "),
  (n%"NavigationActivation", "\
  entry from navigationType "),
  (n%"NavigationCurrentEntryChangeEvent", "\
  NavigationCurrentEntryChangeEvent from navigationType "),
  (n%"NavigationDestination", "\
  getState id index key sameDocument url "),
  (n%"NavigationHistoryEntry", "\
  getState id index key ondispose sameDocument url "),
  (n%"NavigationPrecommitController", "\
  addHandler redirect "),
  (n%"NavigationTransition", "\
  committed finished from navigationType to "),
  (n%"Navigator", "\
  activeVRDisplays adAuctionComponents appCodeName appName appVersion audioSession authentication bluetooth buildID canLoadAdAuctionFencedFrame canShare clearAppBadge \
  clearOriginJoinedAdInterestGroups clipboard connection contacts cookieEnabled cpuPerformance createAuctionNonce createHandwritingRecognizer credentials \
  deprecatedReplaceInURN deprecatedRunAdAuctionEnforcesKAnonymity deviceMemory devicePosture doNotTrack geolocation getAutoplayPolicy getBattery getGamepads \
  getInstalledRelatedApps getInterestGroupAdAuctionData getUserMedia getVRDisplays globalPrivacyControl gpu hardwareConcurrency hid ink install javaEnabled \
  joinAdInterestGroup keyboard language languages leaveAdInterestGroup locks login managed maxTouchPoints mediaCapabilities mediaDevices mediaSession mimeTypes ml \
  mozGetUserMedia onLine oscpu pdfViewerEnabled permissions platform plugins preferences presentation product productSub protectedAudience queryHandwritingRecognizer \
  registerProtocolHandler requestMIDIAccess requestMediaKeySystemAccess runAdAuction scheduling sendBeacon serial serviceWorker setAppBadge share storage storageBuckets \
  taintEnabled unregisterProtocolHandler updateAdInterestGroups usb userActivation userAgent userAgentData vendor vendorSub vibrate virtualKeyboard wakeLock webdriver \
  webkitGetGamepads webkitGetUserMedia webkitPersistentStorage webkitTemporaryStorage windowControlsOverlay xr "),
  (n%"Node", "\
  ATTRIBUTE_NODE CDATA_SECTION_NODE COMMENT_NODE DOCUMENT_FRAGMENT_NODE DOCUMENT_NODE DOCUMENT_POSITION_CONTAINED_BY DOCUMENT_POSITION_CONTAINS \
  DOCUMENT_POSITION_DISCONNECTED DOCUMENT_POSITION_FOLLOWING DOCUMENT_POSITION_IMPLEMENTATION_SPECIFIC DOCUMENT_POSITION_PRECEDING DOCUMENT_TYPE_NODE ELEMENT_NODE \
  ENTITY_NODE ENTITY_REFERENCE_NODE NOTATION_NODE PROCESSING_INSTRUCTION_NODE TEXT_NODE appendChild baseURI childNodes cloneNode compareDocumentPosition contains \
  firstChild getRootNode hasChildNodes insertBefore isConnected isDefaultNamespace isEqualNode isSameNode lastChild lookupNamespaceURI lookupPrefix nextSibling nodeName \
  nodeType nodeValue normalize onselectstart ownerDocument parentElement parentNode previousSibling removeChild replaceChild textContent "),
  (n%"NodeFilter", "\
  FILTER_ACCEPT FILTER_REJECT FILTER_SKIP SHOW_ALL SHOW_ATTRIBUTE SHOW_CDATA_SECTION SHOW_COMMENT SHOW_DOCUMENT SHOW_DOCUMENT_FRAGMENT SHOW_DOCUMENT_TYPE SHOW_ELEMENT \
  SHOW_ENTITY SHOW_ENTITY_REFERENCE SHOW_NOTATION SHOW_PROCESSING_INSTRUCTION SHOW_TEXT acceptNode "),
  (n%"NodeIterator", "\
  detach filter nextNode pointerBeforeReferenceNode previousNode referenceNode root whatToShow "),
  (n%"NodeList", "\
  entries forEach item keys length values "),
  (n%"NodeRange", "\
  endContainer startContainer "),
  (n%"NotRestoredReasonDetails", "\
  reason toJSON "),
  (n%"NotRestoredReasons", "\
  children id name reasons src toJSON url "),
  (n%"OffscreenCanvas", "\
  OffscreenCanvas clearElementGeometry convertToBlob getContext getElementImageDefaultSize height oncontextlost oncontextrestored toBlob transferToImageBitmap \
  updateElementGeometry width "),
  (n%"OffscreenCanvasRenderingContext2D", "\
  arc arcTo beginPath bezierCurveTo canvas clearRect clip closePath commit createConicGradient createImageData createLinearGradient createPattern createRadialGradient \
  direction drawElementImage drawImage ellipse fill fillRect fillStyle fillText filter font fontKerning fontStretch fontVariantCaps getContextAttributes getImageData \
  getLineDash getTransform globalAlpha globalCompositeOperation imageSmoothingEnabled imageSmoothingQuality isContextLost isPointInPath isPointInStroke lang letterSpacing \
  lineCap lineDashOffset lineJoin lineTo lineWidth measureText miterLimit moveTo putImageData quadraticCurveTo rect reset resetTransform restore rotate roundRect save \
  scale setLineDash setTransform shadowBlur shadowColor shadowOffsetX shadowOffsetY stroke strokeRect strokeStyle strokeText textAlign textBaseline textRendering \
  transform translate wordSpacing "),
  (n%"Origin", "\
  Origin from isSameOrigin isSameSite opaque "),
  (n%"PageRevealEvent", "\
  PageRevealEvent viewTransition "),
  (n%"PageSwapEvent", "\
  PageSwapEvent activation viewTransition "),
  (n%"PageTransitionEvent", "\
  PageTransitionEvent persisted "),
  (n%"Path2D", "\
  Path2D addPath arc arcTo bezierCurveTo closePath ellipse lineTo moveTo quadraticCurveTo rect roundRect "),
  (n%"Plugin", "\
  description filename item length name namedItem "),
  (n%"PluginArray", "\
  item length namedItem refresh "),
  (n%"PointerEvent", "\
  PointerEvent altitudeAngle azimuthAngle getCoalescedEvents getPredictedEvents height isPrimary persistentDeviceId pointerId pointerType pressure tangentialPressure \
  tiltX tiltY twist width "),
  (n%"PopStateEvent", "\
  PopStateEvent hasUAVisualTransition state "),
  (n%"ProcessingInstruction", "\
  getAttribute getAttributeNames hasAttribute hasAttributes removeAttribute setAttribute sheet target toggleAttribute "),
  (n%"PromiseRejectionEvent", "\
  PromiseRejectionEvent promise reason "),
  (n%"QuotaExceededError", "\
  QuotaExceededError quota requested "),
  (n%"RadioNodeList", "\
  value "),
  (n%"Range", "\
  END_TO_END END_TO_START NODE_AFTER NODE_BEFORE NODE_BEFORE_AND_AFTER NODE_INSIDE Range START_TO_END START_TO_START cloneContents cloneRange collapse collapsed \
  commonAncestorContainer compareBoundaryPoints compareNode comparePoint createContextualFragment deleteContents detach endContainer endOffset expand extractContents \
  getBoundingClientRect getClientRects insertNode intersectsNode isPointInRange selectNode selectNodeContents setEnd setEndAfter setEndBefore setStart setStartAfter \
  setStartBefore startContainer startOffset surroundContents toString "),
  (n%"Sanitizer", "\
  Sanitizer allowAttribute allowElement allowProcessingInstruction get removeAttribute removeElement removeProcessingInstruction removeUnsafe replaceElementWithChildren \
  setComments setDataAttributes setJavascriptURLs "),
  (n%"ShadowRoot", "\
  activeElement adoptedStyleSheets appendHTML appendHTMLUnsafe clonable customElementRegistry delegatesFocus elementFromPoint elementsFromPoint fullscreenElement \
  getAnimations getHTML getSelection host innerHTML mode mozFullScreenElement onslotchange pictureInPictureElement pointerLockElement prependHTML prependHTMLUnsafe \
  referenceTarget serializable setHTML setHTMLUnsafe slotAssignment streamAppendHTML streamAppendHTMLUnsafe streamHTML streamHTMLUnsafe streamPrependHTML \
  streamPrependHTMLUnsafe styleSheets "),
  (n%"SharedWorker", "\
  SharedWorker onerror port "),
  (n%"SharedWorkerGlobalScope", "\
  close name onconnect "),
  (n%"StaticRange", "\
  StaticRange collapsed endContainer endOffset startContainer startOffset "),
  (n%"Storage", "\
  clear getItem key length removeItem setItem "),
  (n%"StorageEvent", "\
  StorageEvent initStorageEvent key newValue oldValue storageArea url "),
  (n%"SubmitEvent", "\
  SubmitEvent submitter "),
  (n%"Text", "\
  Text assignedSlot convertPointFromNode convertQuadFromNode convertRectFromNode getBoxQuads splitText wholeText "),
  (n%"TextDecoder", "\
  TextDecoder decode encoding fatal ignoreBOM "),
  (n%"TextDecoderStream", "\
  TextDecoderStream encoding fatal ignoreBOM readable writable "),
  (n%"TextEncoder", "\
  TextEncoder encode encodeInto encoding "),
  (n%"TextEncoderStream", "\
  TextEncoderStream encoding readable writable "),
  (n%"TextMetrics", "\
  actualBoundingBoxAscent actualBoundingBoxDescent actualBoundingBoxLeft actualBoundingBoxRight alphabeticBaseline emHeightAscent emHeightDescent fontBoundingBoxAscent \
  fontBoundingBoxDescent hangingBaseline ideographicBaseline width "),
  (n%"TextTrack", "\
  activeCues addCue cues id inBandMetadataTrackDispatchType kind label language mode oncuechange removeCue sourceBuffer "),
  (n%"TextTrackCue", "\
  endTime getCueAsHTML id onenter onexit pauseOnExit startTime track "),
  (n%"TextTrackCueList", "\
  getCueById item length "),
  (n%"TextTrackList", "\
  getTrackById item length onaddtrack onchange onremovetrack "),
  (n%"TimeRanges", "\
  end length start "),
  (n%"ToggleEvent", "\
  ToggleEvent newState oldState source "),
  (n%"TrackEvent", "\
  TrackEvent track "),
  (n%"TreeWalker", "\
  currentNode filter firstChild lastChild nextNode nextSibling parentNode previousNode previousSibling root whatToShow "),
  (n%"UIEvent", "\
  SCROLL_PAGE_DOWN SCROLL_PAGE_UP UIEvent detail initUIEvent layerX layerY pageX pageY pseudoTarget rangeOffset rangeParent sourceCapabilities view which "),
  (n%"URL", "\
  URL canParse createObjectURL hash host hostname href origin parse password pathname port protocol revokeObjectURL search searchParams toJSON toString username "),
  (n%"URLSearchParams", "\
  URLSearchParams append delete entries forEach get getAll has keys set size sort toString values "),
  (n%"UserActivation", "\
  hasBeenActive isActive "),
  (n%"ValidityState", "\
  badInput customError patternMismatch rangeOverflow rangeUnderflow stepMismatch tooLong tooShort typeMismatch valid valueMissing "),
  (n%"VideoTrack", "\
  configuration id kind label language selected sourceBuffer "),
  (n%"VideoTrackList", "\
  getTrackById item length onaddtrack onchange onremovetrack selectedIndex "),
  (n%"VisibilityStateEntry", "\
  duration entryType name startTime "),
  (n%"Window", "\
  PERSISTENT TEMPORARY alert atob blur btoa cancelAnimationFrame cancelIdleCallback captureEvents clearInterval clearTimeout clientInformation close closed confirm \
  cookieStore crashReport createImageBitmap credentialless crossOriginIsolated customElements devicePixelRatio document documentPictureInPicture dump event external fence \
  fetchLater find focus frameElement frames fullScreen getComputedStyle getDefaultComputedStyle getDigitalGoodsService getScreenDetails getSelection history innerHeight \
  innerWidth isSecureContext launchQueue length localStorage location locationbar matchMedia maximize menubar minimize moveBy moveTo mozInnerScreenX mozInnerScreenY name \
  navigation navigator onabort onafterprint onappinstalled onauxclick onbeforeinput onbeforeinstallprompt onbeforematch onbeforeprint onbeforetoggle onbeforeunload onblur \
  oncancel oncanplay oncanplaythrough onchange onclick onclose oncommand oncontextlost oncontextmenu oncontextrestored oncopy oncuechange oncut ondblclick ondevicemotion \
  ondeviceorientation ondeviceorientationabsolute ondrag ondragend ondragenter ondragleave ondragover ondragstart ondrop ondurationchange onemptied onended onerror \
  onfocus onformdata ongamepadconnected ongamepaddisconnected onhashchange oninput oninvalid onkeydown onkeypress onkeyup onlanguagechange onload onloadeddata \
  onloadedmetadata onloadstart onmessage onmessageerror onmousedown onmouseenter onmouseleave onmousemove onmouseout onmouseover onmouseup onoffline ononline \
  onorientationchange onpagehide onpagereveal onpageshow onpageswap onpaste onpause onplay onplaying onpopstate onprogress onratechange onrejectionhandled onreset \
  onresize onscroll onscrollend onscrollsnapchange onscrollsnapchanging onsecuritypolicyviolation onseeked onseeking onselect onslotchange onstalled onstorage onsubmit \
  onsuspend ontimeupdate ontoggle onunhandledrejection onunload onvolumechange onvrdisplayactivate onvrdisplayconnect onvrdisplaydeactivate onvrdisplaydisconnect \
  onvrdisplaypresentchange onwaiting onwebkitanimationend onwebkitanimationiteration onwebkitanimationstart onwebkittransitionend onwheel open opener orientation origin \
  originAgentCluster outerHeight outerWidth pageXOffset pageYOffset parent personalbar postMessage print prompt pushManager queryLocalFonts queueMicrotask releaseEvents \
  reportError requestAnimationFrame requestIdleCallback requestResize resizeBy resizeTo restore screen screenLeft screenTop screenX screenY scroll scrollBy scrollByLines \
  scrollByPages scrollMaxX scrollMaxY scrollTo scrollX scrollY scrollbars self sessionStorage setInterval setResizable setTimeout sharedStorage showDirectoryPicker \
  showOpenFilePicker showSaveFilePicker speechSynthesis status statusbar stop structuredClone styleMedia toolbar top updateCommands viewport visualViewport \
  webkitConvertPointFromNodeToPage webkitConvertPointFromPageToNode webkitRequestAnimationFrame webkitRequestFileSystem webkitResolveLocalFileSystemURL window "),
  (n%"Worker", "\
  Worker onerror onmessage onmessageerror postMessage terminate "),
  (n%"WorkerGlobalScope", "\
  atob btoa clearInterval clearTimeout createImageBitmap crossOriginIsolated dump fonts importScripts isSecureContext location navigator onerror onlanguagechange \
  onoffline ononline onrejectionhandled onsecuritypolicyviolation onunhandledrejection origin queueMicrotask reportError self setInterval setTimeout structuredClone "),
  (n%"WorkerLocation", "\
  hash host hostname href origin pathname port protocol search toString "),
  (n%"WorkerNavigator", "\
  appCodeName appName appVersion connection deviceMemory globalPrivacyControl gpu hardwareConcurrency hid language languages locks mediaCapabilities ml onLine oscpu \
  permissions platform product productSub serial serviceWorker storage storageBuckets taintEnabled usb userAgent userAgentData vendor vendorSub "),
  (n%"Worklet", "\
  addModule "),
  (n%"XMLSerializer", "\
  XMLSerializer serializeToString "),
  (n%"XPathEvaluator", "\
  XPathEvaluator createExpression createNSResolver evaluate "),
  (n%"XPathExpression", "\
  evaluate "),
  (n%"XPathNSResolver", "\
  lookupNamespaceURI "),
  (n%"XPathResult", "\
  ANY_TYPE ANY_UNORDERED_NODE_TYPE BOOLEAN_TYPE FIRST_ORDERED_NODE_TYPE NUMBER_TYPE ORDERED_NODE_ITERATOR_TYPE ORDERED_NODE_SNAPSHOT_TYPE STRING_TYPE \
  UNORDERED_NODE_ITERATOR_TYPE UNORDERED_NODE_SNAPSHOT_TYPE booleanValue invalidIteratorState iterateNext numberValue resultType singleNodeValue snapshotItem \
  snapshotLength stringValue "),
  (n%"XSLTProcessor", "\
  XSLTProcessor clearParameters getParameter importStylesheet removeParameter reset setParameter transformToDocument transformToFragment ")]

/-- What a browser has on an interface itself, and lean-web's texts declare for one that it inherits from. Only a script that asks for an object's own properties sees it. -/
def alsoOn : List (Name × String) := [
  (n%"HTMLBodyElement", "onblur onerror onfocus onload onresize onscroll"),
  (n%"HTMLFrameSetElement", "onblur onerror onfocus onload onresize onscroll"),
  (n%"HTMLOptionsCollection", "item namedItem"),
  (n%"HTMLScriptElement", "innerText textContent"),
  (n%"ShadowRoot", "getElementById")]

/-- What lean-web's texts declare for an interface, and not all of the browsers have. -/
def lacking : List (Name × String) := [
  (n%"AudioTrack", "\
  enabled id kind label language "),
  (n%"AudioTrackList", "\
  getTrackById length "),
  (n%"CanvasRenderingContext2D", "\
  filter fontKerning fontStretch fontVariantCaps imageSmoothingQuality isContextLost lang textRendering "),
  (n%"Document", "\
  moveBefore oncontextlost oncontextrestored parseHTML "),
  (n%"DocumentFragment", "\
  moveBefore "),
  (n%"Element", "\
  moveBefore setHTML "),
  (n%"External", "\
  AddSearchProvider IsSearchProviderInstalled "),
  (n%"HTMLAreaElement", "\
  hreflang type "),
  (n%"HTMLBodyElement", "\
  onpagereveal onpageswap "),
  (n%"HTMLElement", "\
  accessKeyLabel autocapitalize autocorrect enterKeyHint headingOffset headingReset oncontextlost oncontextrestored writingSuggestions "),
  (n%"HTMLFrameSetElement", "\
  onpagereveal onpageswap "),
  (n%"HTMLImageElement", "\
  controls "),
  (n%"HTMLInputElement", "\
  alpha colorSpace "),
  (n%"HTMLMediaElement", "\
  audioTracks fastSeek getStartDate loading videoTracks "),
  (n%"HTMLSelectElement", "\
  showPicker "),
  (n%"HTMLVideoElement", "\
  playsInline "),
  (n%"ImageData", "\
  colorSpace pixelFormat "),
  (n%"MessagePort", "\
  onclose "),
  (n%"MimeType", "\
  description enabledPlugin suffixes type "),
  (n%"Navigator", "\
  oscpu registerProtocolHandler taintEnabled unregisterProtocolHandler "),
  (n%"NodeRange", "\
  endContainer startContainer "),
  (n%"NotRestoredReasonDetails", "\
  reason toJSON "),
  (n%"NotRestoredReasons", "\
  children id name reasons src toJSON url "),
  (n%"OffscreenCanvas", "\
  oncontextlost oncontextrestored "),
  (n%"OffscreenCanvasRenderingContext2D", "\
  filter fontKerning fontStretch fontVariantCaps getContextAttributes imageSmoothingQuality isContextLost lang textRendering "),
  (n%"Origin", "\
  from isSameOrigin isSameSite opaque "),
  (n%"ProcessingInstruction", "\
  getAttribute getAttributeNames hasAttribute hasAttributes removeAttribute setAttribute toggleAttribute "),
  (n%"QuotaExceededError", "\
  quota requested "),
  (n%"Sanitizer", "\
  allowAttribute allowElement allowProcessingInstruction get removeAttribute removeElement removeProcessingInstruction removeUnsafe replaceElementWithChildren setComments \
  setDataAttributes "),
  (n%"ShadowRoot", "\
  setHTML "),
  (n%"TextMetrics", "\
  emHeightAscent emHeightDescent "),
  (n%"TextTrack", "\
  inBandMetadataTrackDispatchType "),
  (n%"VideoTrack", "\
  id kind label language selected "),
  (n%"VideoTrackList", "\
  getTrackById length selectedIndex "),
  (n%"VisibilityStateEntry", "\
  duration entryType name startTime "),
  (n%"Window", "\
  external "),
  (n%"Worker", "\
  onmessageerror ")]

/-- What a script can't declare again, or of which nobody knows it. -/
def fixed : String := "Infinity InstallTrigger NaN chrome document location netscape safari sidebar top undefined webkit window"

/-- What the global object of a browser has, or inherits. -/
def ofTheGlobal : String := "\
  AbortController AbortPaymentEvent AbortSignal AbsoluteOrientationSensor AbstractRange Accelerometer AggregateError AmbientLightSensor AnalyserNode Animation \
  AnimationEffect AnimationEvent AnimationPlaybackEvent AnimationTimeline AnimationTrigger Array ArrayBuffer AsyncDisposableStack AsyncFunction AsyncGenerator \
  AsyncGeneratorFunction AsyncIterator Atomics Attr Audio AudioBuffer AudioBufferSourceNode AudioContext AudioData AudioDecoder AudioDestinationNode AudioEncoder \
  AudioListener AudioNode AudioParam AudioParamMap AudioPlaybackStats AudioProcessingEvent AudioScheduledSourceNode AudioSession AudioSinkInfo AudioTrack \
  AudioTrackConfiguration AudioTrackList AudioWorklet AudioWorkletGlobalScope AudioWorkletNode AudioWorkletProcessor AuthenticatorAssertionResponse \
  AuthenticatorAttestationResponse AuthenticatorResponse AutofillEvent BackgroundFetchEvent BackgroundFetchManager BackgroundFetchRecord BackgroundFetchRegistration \
  BackgroundFetchUpdateUIEvent BarProp BarcodeDetector BaseAudioContext BatteryManager BeforeInstallPromptEvent BeforeUnloadEvent BigInt BigInt64Array BigUint64Array \
  BiquadFilterNode Blob BlobEvent Bluetooth BluetoothAdvertisingEvent BluetoothCharacteristicProperties BluetoothDevice BluetoothLEScan BluetoothManufacturerDataMap \
  BluetoothRemoteGATTCharacteristic BluetoothRemoteGATTDescriptor BluetoothRemoteGATTServer BluetoothRemoteGATTService BluetoothServiceDataMap BluetoothUUID Boolean \
  BroadcastChannel BrowserCaptureMediaStreamTrack BufferedChangeEvent ByteLengthQueuingStrategy CDATASection CSPViolationReportBody CSS CSSAnimation CSSColorValue \
  CSSConditionRule CSSContainerRule CSSCounterStyleRule CSSCustomMediaRule CSSFontFaceDescriptors CSSFontFaceRule CSSFontFeatureValuesMap CSSFontFeatureValuesRule \
  CSSFontPaletteValuesRule CSSFunctionDeclarations CSSFunctionDescriptors CSSFunctionRule CSSGroupingRule CSSHSL CSSHWB CSSImageValue CSSImportRule CSSKeyframeRule \
  CSSKeyframesRule CSSKeywordValue CSSLayerBlockRule CSSLayerStatementRule CSSMarginRule CSSMathClamp CSSMathInvert CSSMathMax CSSMathMin CSSMathNegate CSSMathProduct \
  CSSMathSum CSSMathValue CSSMatrixComponent CSSMediaRule CSSMixinRule CSSMozDocumentRule CSSNamespaceRule CSSNestedDeclarations CSSNumericArray CSSNumericValue \
  CSSPageDescriptors CSSPageRule CSSPerspective CSSPositionTryDescriptors CSSPositionTryRule CSSPositionValue CSSPrimitiveValue CSSPropertyRule CSSPseudoElement CSSRGB \
  CSSRotate CSSRule CSSRuleList CSSScale CSSScopeRule CSSSkew CSSSkewX CSSSkewY CSSStartingStyleRule CSSStyleDeclaration CSSStyleProperties CSSStyleRule CSSStyleSheet \
  CSSStyleValue CSSSupportsRule CSSTransformComponent CSSTransformValue CSSTransition CSSTranslate CSSUnitValue CSSUnparsedValue CSSValue CSSValueList \
  CSSVariableReferenceValue CSSViewTransitionRule Cache CacheStorage CameraMovedEvent CanMakePaymentEvent CanvasCaptureMediaStream CanvasCaptureMediaStreamTrack \
  CanvasFilter CanvasGradient CanvasPaintEvent CanvasPattern CanvasRenderingContext2D CaptureController CaretPosition ChannelMergerNode ChannelSplitterNode \
  ChapterInformation CharacterBoundsUpdateEvent CharacterData Client Clients Clipboard ClipboardChangeEvent ClipboardEvent ClipboardItem CloseEvent CloseWatcher \
  CommandEvent Comment CompositionEvent CompressionStream ConstantSourceNode ContactAddress ContactsManager ContentIndex ContentIndexEvent \
  ContentVisibilityAutoStateChangeEvent ConvolverNode CookieChangeEvent CookieStore CookieStoreManager Coordinates CountQueuingStrategy Counter CrashReportContext \
  CreateMonitor Credential CredentialsContainer CropTarget Crypto CryptoKey CustomElementRegistry CustomEvent CustomStateSet DOMError DOMException DOMImplementation \
  DOMMatrix DOMMatrixReadOnly DOMParser DOMPoint DOMPointReadOnly DOMQuad DOMRect DOMRectList DOMRectReadOnly DOMStringList DOMStringMap DOMTokenList DataCue DataTransfer \
  DataTransferItem DataTransferItemList DataView Date DecompressionStream DedicatedWorkerGlobalScope DelayNode DelegatedInkTrailPresenter DeprecationReportBody \
  DeviceMotionEvent DeviceMotionEventAcceleration DeviceMotionEventRotationRate DeviceOrientationEvent DevicePosture DigitalCredential Directory DisposableStack Document \
  DocumentFragment DocumentPictureInPicture DocumentPictureInPictureEvent DocumentTimeline DocumentType DragEvent DynamicsCompressorNode EditContext Element \
  ElementGeometryUpdateEvent ElementImage ElementInternals EncodedAudioChunk EncodedVideoChunk EnterPictureInPictureEvent Error ErrorEvent EvalError Event EventCounts \
  EventListener EventSource EventTarget ExtendableCookieChangeEvent ExtendableEvent ExtendableMessageEvent External EyeDropper FaceDetector FeaturePolicy \
  FederatedCredential Fence FencedFrameConfig FetchEvent FetchLaterResult File FileList FileReader FileReaderSync FileSystem FileSystemDirectoryEntry \
  FileSystemDirectoryHandle FileSystemDirectoryReader FileSystemEntry FileSystemFileEntry FileSystemFileHandle FileSystemHandle FileSystemObserver FileSystemSync \
  FileSystemSyncAccessHandle FileSystemWritableFileStream FinalizationRegistry Float16Array Float32Array Float64Array FocusEvent FontData FontFace FontFaceSet \
  FontFaceSetLoadEvent FormData FormDataEvent FragmentDirective Function GPU GPUAdapter GPUAdapterInfo GPUBindGroup GPUBindGroupLayout GPUBuffer GPUBufferUsage \
  GPUCanvasContext GPUColorWrite GPUCommandBuffer GPUCommandEncoder GPUCompilationInfo GPUCompilationMessage GPUComputePassEncoder GPUComputePipeline GPUDevice \
  GPUDeviceLostInfo GPUError GPUExternalTexture GPUInternalError GPUMapMode GPUOutOfMemoryError GPUPipelineError GPUPipelineLayout GPUQuerySet GPUQueue GPURenderBundle \
  GPURenderBundleEncoder GPURenderPassEncoder GPURenderPipeline GPUSampler GPUShaderModule GPUShaderStage GPUSupportedFeatures GPUSupportedLimits GPUTexture \
  GPUTextureUsage GPUTextureView GPUUncapturedErrorEvent GPUValidationError GainNode Gamepad GamepadButton GamepadEvent GamepadHapticActuator GamepadPose Generator \
  GeneratorFunction Geolocation GeolocationCoordinates GeolocationPosition GeolocationPositionError GestureEvent GravitySensor Gyroscope HID HIDConnectionEvent HIDDevice \
  HIDInputReportEvent HMDVRDevice HTMLAllCollection HTMLAnchorElement HTMLAreaElement HTMLAudioElement HTMLBRElement HTMLBaseElement HTMLBodyElement HTMLButtonElement \
  HTMLCameraElement HTMLCanvasElement HTMLCollection HTMLDListElement HTMLDataElement HTMLDataListElement HTMLDetailsElement HTMLDialogElement HTMLDirectoryElement \
  HTMLDivElement HTMLDocument HTMLElement HTMLEmbedElement HTMLFencedFrameElement HTMLFieldSetElement HTMLFontElement HTMLFormControlsCollection HTMLFormElement \
  HTMLFrameElement HTMLFrameSetElement HTMLGeolocationElement HTMLHRElement HTMLHeadElement HTMLHeadingElement HTMLHtmlElement HTMLIFrameElement HTMLImageElement \
  HTMLInputElement HTMLInstallElement HTMLLIElement HTMLLabelElement HTMLLegendElement HTMLLinkElement HTMLMapElement HTMLMarqueeElement HTMLMediaElement HTMLMenuElement \
  HTMLMetaElement HTMLMeterElement HTMLMicrophoneElement HTMLModElement HTMLModelElement HTMLOListElement HTMLObjectElement HTMLOptGroupElement HTMLOptionElement \
  HTMLOptionsCollection HTMLOutputElement HTMLParagraphElement HTMLParamElement HTMLPictureElement HTMLPreElement HTMLProgressElement HTMLQuoteElement HTMLScriptElement \
  HTMLSelectElement HTMLSelectedContentElement HTMLSlotElement HTMLSourceElement HTMLSpanElement HTMLStyleElement HTMLTableCaptionElement HTMLTableCellElement \
  HTMLTableColElement HTMLTableElement HTMLTableRowElement HTMLTableSectionElement HTMLTemplateElement HTMLTextAreaElement HTMLTimeElement HTMLTitleElement \
  HTMLTrackElement HTMLUListElement HTMLUnknownElement HTMLUserMediaElement HTMLVideoElement HandwritingStroke HashChangeEvent Headers Highlight HighlightRegistry History \
  IDBCursor IDBCursorWithValue IDBDatabase IDBFactory IDBIndex IDBKeyRange IDBObjectStore IDBOpenDBRequest IDBRecord IDBRequest IDBTransaction IDBVersionChangeEvent \
  IIRFilterNode IdentityCredential IdentityCredentialError IdentityProvider IdleDeadline IdleDetector Image ImageBitmap ImageBitmapRenderingContext ImageCapture ImageData \
  ImageDecoder ImageTrack ImageTrackList Infinity Ink InputDeviceCapabilities InputDeviceInfo InputEvent InstallEvent InstallResultEvent InstallTrigger Int16Array \
  Int32Array Int8Array IntegrityViolationReportBody InteractionContentfulPaint InterestEvent InternalError IntersectionObserver IntersectionObserverEntry \
  InterventionReportBody Intl Iterator JSON KeyEvent Keyboard KeyboardEvent KeyboardLayoutMap KeyframeEffect LanguageDetector LanguageModel LanguageModelToolCall \
  LanguageModelToolError LanguageModelToolSuccess LargestContentfulPaint LaunchParams LaunchQueue LayoutShift LayoutShiftAttribution LinearAccelerationSensor Location \
  Lock LockManager MIDIAccess MIDIConnectionEvent MIDIInput MIDIInputMap MIDIMessageEvent MIDIOutput MIDIOutputMap MIDIPort ML MLContext MLGraph MLGraphBuilder MLOperand \
  MLTensor Magnetometer ManagedMediaSource ManagedSourceBuffer Map Math MathMLAnchorElement MathMLElement MathMLMathElement MediaCapabilities MediaController \
  MediaDeviceInfo MediaDevices MediaElementAudioSourceNode MediaEncryptedEvent MediaError MediaKeyError MediaKeyMessageEvent MediaKeySession MediaKeyStatusMap \
  MediaKeySystemAccess MediaKeys MediaList MediaMetadata MediaQueryList MediaQueryListEvent MediaRecorder MediaRecorderErrorEvent MediaSession MediaSource \
  MediaSourceHandle MediaStream MediaStreamAudioDestinationNode MediaStreamAudioSourceNode MediaStreamEvent MediaStreamTrack MediaStreamTrackAudioSourceNode \
  MediaStreamTrackAudioStats MediaStreamTrackEvent MediaStreamTrackGenerator MediaStreamTrackHandle MediaStreamTrackProcessor MediaStreamTrackVideoStats \
  MerchantValidationEvent MessageChannel MessageEvent MessagePort Metadata MimeType MimeTypeArray MouseEvent MouseScrollEvent MutationEvent MutationObserver \
  MutationRecord NDEFMessage NDEFReader NDEFReadingEvent NDEFRecord NaN NamedNodeMap NavigateEvent Navigation NavigationActivation NavigationCurrentEntryChangeEvent \
  NavigationDestination NavigationHistoryEntry NavigationPrecommitController NavigationPreloadManager NavigationTransition Navigator NavigatorLogin NavigatorManagedData \
  NavigatorUAData NetworkInformation Node NodeFilter NodeIterator NodeList NodeRange NotRestoredReasonDetails NotRestoredReasons Notification NotificationEvent Number \
  OTPCredential Object Observable OfflineAudioCompletionEvent OfflineAudioContext OffscreenCanvas OffscreenCanvasRenderingContext2D OpaqueRange Option OrientationSensor \
  Origin OscillatorNode OverconstrainedError OverconstrainedErrorEvent OverscrollEvent PERSISTENT PageRevealEvent PageSwapEvent PageTransitionEvent \
  PaintRenderingContext2D PaintRequest PaintRequestList PaintSize PaintWorkletGlobalScope PannerNode PasswordCredential Path2D PaymentAddress PaymentManager \
  PaymentMethodChangeEvent PaymentRequest PaymentRequestEvent PaymentRequestUpdateEvent PaymentResponse Performance PerformanceContainerTiming PerformanceElementTiming \
  PerformanceEntry PerformanceEventTiming PerformanceLongAnimationFrameTiming PerformanceLongTaskTiming PerformanceMark PerformanceMeasure PerformanceNavigation \
  PerformanceNavigationTiming PerformanceObserver PerformanceObserverEntryList PerformancePaintTiming PerformanceResourceTiming PerformanceScriptTiming \
  PerformanceServerTiming PerformanceSoftNavigation PerformanceTiming PerformanceTimingConfidence PeriodicSyncEvent PeriodicSyncManager PeriodicWave PermissionStatus \
  Permissions PermissionsPolicy PictureInPictureEvent PictureInPictureWindow Plugin PluginArray PointerEvent Policy PopStateEvent PopupBlockedEvent PositionError \
  PositionSensorVRDevice PreferenceManager PreferenceObject Presentation PresentationAvailability PresentationConnection PresentationConnectionAvailableEvent \
  PresentationConnectionCloseEvent PresentationConnectionList PresentationReceiver PresentationRequest PressureObserver PressureRecord ProcessingInstruction Profiler \
  ProgressEvent Promise PromiseRejectionEvent ProtectedAudience Proxy PublicKeyCredential PushEvent PushManager PushMessageData PushSubscription \
  PushSubscriptionChangeEvent PushSubscriptionOptions QuotaExceededError RGBColor RTCCertificate RTCDTMFSender RTCDTMFToneChangeEvent RTCDataChannel RTCDataChannelEvent \
  RTCDtlsTransport RTCEncodedAudioFrame RTCEncodedVideoFrame RTCError RTCErrorEvent RTCIceCandidate RTCIceCandidatePair RTCIceTransport RTCIdentityAssertion \
  RTCPeerConnection RTCPeerConnectionIceErrorEvent RTCPeerConnectionIceEvent RTCRtpReceiver RTCRtpScriptTransform RTCRtpScriptTransformer RTCRtpSender RTCRtpTransceiver \
  RTCSctpTransport RTCSessionDescription RTCStatsReport RTCTrackEvent RTCTransformEvent RadioNodeList Range RangeError ReadableByteStreamController ReadableStream \
  ReadableStreamBYOBReader ReadableStreamBYOBRequest ReadableStreamDefaultController ReadableStreamDefaultReader Rect ReferenceError Reflect RegExp \
  RelativeOrientationSensor RemotePlayback Report ReportBody ReportingObserver Request ResizeObserver ResizeObserverEntry ResizeObserverSize Response RestrictionTarget \
  SQLTransaction SVGAElement SVGAngle SVGAnimateElement SVGAnimateMotionElement SVGAnimateTransformElement SVGAnimatedAngle SVGAnimatedBoolean SVGAnimatedEnumeration \
  SVGAnimatedInteger SVGAnimatedLength SVGAnimatedLengthList SVGAnimatedNumber SVGAnimatedNumberList SVGAnimatedPreserveAspectRatio SVGAnimatedRect SVGAnimatedString \
  SVGAnimatedTransformList SVGAnimationElement SVGCircleElement SVGClipPathElement SVGComponentTransferFunctionElement SVGDefsElement SVGDescElement SVGElement \
  SVGEllipseElement SVGFEBlendElement SVGFEColorMatrixElement SVGFEComponentTransferElement SVGFECompositeElement SVGFEConvolveMatrixElement SVGFEDiffuseLightingElement \
  SVGFEDisplacementMapElement SVGFEDistantLightElement SVGFEDropShadowElement SVGFEFloodElement SVGFEFuncAElement SVGFEFuncBElement SVGFEFuncGElement SVGFEFuncRElement \
  SVGFEGaussianBlurElement SVGFEImageElement SVGFEMergeElement SVGFEMergeNodeElement SVGFEMorphologyElement SVGFEOffsetElement SVGFEPointLightElement \
  SVGFESpecularLightingElement SVGFESpotLightElement SVGFETileElement SVGFETurbulenceElement SVGFilterElement SVGForeignObjectElement SVGGElement SVGGeometryElement \
  SVGGradientElement SVGGraphicsElement SVGImageElement SVGLength SVGLengthList SVGLineElement SVGLinearGradientElement SVGMPathElement SVGMarkerElement SVGMaskElement \
  SVGMatrix SVGMetadataElement SVGNumber SVGNumberList SVGPathElement SVGPatternElement SVGPoint SVGPointList SVGPolygonElement SVGPolylineElement SVGPreserveAspectRatio \
  SVGRadialGradientElement SVGRect SVGRectElement SVGSVGElement SVGScriptElement SVGSetElement SVGStopElement SVGStringList SVGStyleElement SVGSwitchElement \
  SVGSymbolElement SVGTSpanElement SVGTextContentElement SVGTextElement SVGTextPathElement SVGTextPositioningElement SVGTitleElement SVGTransform SVGTransformList \
  SVGUnitTypes SVGUseElement SVGViewElement SVGViewSpec Sanitizer Scheduler Scheduling Screen ScreenDetailed ScreenDetails ScreenOrientation ScriptProcessorNode \
  ScrollAreaEvent ScrollTimeline SecurityPolicyViolationEvent Selection Sensor SensorErrorEvent Serial SerialPort ServiceWorker ServiceWorkerContainer \
  ServiceWorkerGlobalScope ServiceWorkerRegistration Set ShadowRoot SharedArrayBuffer SharedStorage SharedStorageAppendMethod SharedStorageClearMethod \
  SharedStorageDeleteMethod SharedStorageModifierMethod SharedStorageSetMethod SharedStorageWorklet SharedStorageWorkletGlobalScope SharedWorker SharedWorkerGlobalScope \
  SnapEvent SourceBuffer SourceBufferList SpeechGrammar SpeechGrammarList SpeechRecognition SpeechRecognitionAlternative SpeechRecognitionErrorEvent \
  SpeechRecognitionEvent SpeechRecognitionPhrase SpeechRecognitionResult SpeechRecognitionResultList SpeechSynthesis SpeechSynthesisErrorEvent SpeechSynthesisEvent \
  SpeechSynthesisUtterance SpeechSynthesisVoice StaticRange StereoPannerNode Storage StorageAccessHandle StorageBucket StorageBucketManager StorageEvent StorageManager \
  String StyleMedia StylePropertyMap StylePropertyMapReadOnly StyleSheet StyleSheetList SubmitEvent Subscriber SubtleCrypto Summarizer SuppressedError Symbol SyncEvent \
  SyncManager SyntaxError TEMPORARY TaskAttributionTiming TaskController TaskPriorityChangeEvent TaskSignal Temporal Text TextDecoder TextDecoderStream TextDetector \
  TextEncoder TextEncoderStream TextEvent TextFormat TextFormatUpdateEvent TextMetrics TextTrack TextTrackCue TextTrackCueList TextTrackList TextUpdateEvent TimeEvent \
  TimeRanges TimelineTrigger TimelineTriggerRange TimelineTriggerRangeList ToggleEvent Touch TouchEvent TouchList TrackEvent TransformStream \
  TransformStreamDefaultController TransitionEvent Translator TreeWalker TrustedHTML TrustedHTMLParserOptions TrustedScript TrustedScriptURL TrustedTypePolicy \
  TrustedTypePolicyFactory TypeError TypedArray UIEvent URIError URL URLPattern URLSearchParams USB USBAlternateInterface USBConfiguration USBConnectionEvent USBDevice \
  USBEndpoint USBInTransferResult USBInterface USBIsochronousInTransferPacket USBIsochronousInTransferResult USBIsochronousOutTransferPacket \
  USBIsochronousOutTransferResult USBOutTransferResult Uint16Array Uint32Array Uint8Array Uint8ClampedArray UserActivation UserMessageHandler UserMessageHandlersNamespace \
  VRDisplay VRDisplayCapabilities VRDisplayEvent VREyeParameters VRFieldOfView VRFrameData VRPose VRStageParameters VTTCue VTTRegion ValidityState VideoColorSpace \
  VideoDecoder VideoEncoder VideoFrame VideoPlaybackQuality VideoTrack VideoTrackConfiguration VideoTrackGenerator VideoTrackList ViewTimeline ViewTransition \
  ViewTransitionTypeSet Viewport VirtualKeyboard VirtualKeyboardGeometryChangeEvent VisibilityStateEntry VisualViewport WGSLLanguageFeatures WakeLock WakeLockSentinel \
  WaveShaperNode WeakMap WeakRef WeakSet WebAssembly WebAuthnOperationException WebGL2RenderingContext WebGLActiveInfo WebGLBuffer WebGLContextEvent WebGLFramebuffer \
  WebGLObject WebGLProgram WebGLQuery WebGLRenderbuffer WebGLRenderingContext WebGLSampler WebGLShader WebGLShaderPrecisionFormat WebGLSync WebGLTexture \
  WebGLTimerQueryEXT WebGLTransformFeedback WebGLUniformLocation WebGLVertexArrayObject WebGLVertexArrayObjectOES WebKitAnimationEvent WebKitCSSMatrix \
  WebKitMutationObserver WebKitNamespace WebKitPoint WebKitTransitionEvent WebSocket WebSocketError WebSocketStream WebTransport WebTransportBidirectionalStream \
  WebTransportDatagramDuplexStream WebTransportDatagramsWritable WebTransportError WebTransportReceiveStream WebTransportSendGroup WebTransportSendStream WheelEvent \
  Window WindowClient WindowControlsOverlay WindowControlsOverlayGeometryChangeEvent Worker WorkerGlobalScope WorkerLocation WorkerNavigator Worklet WorkletGlobalScope \
  WorkletPerformance WritableStream WritableStreamDefaultController WritableStreamDefaultWriter XMLDocument XMLHttpRequest XMLHttpRequestEventTarget \
  XMLHttpRequestProgressEvent XMLHttpRequestUpload XMLSerializer XPathEvaluator XPathExpression XPathNSResolver XPathResult XRAnchor XRAnchorSet XRBody XRBodySpace \
  XRBoundedReferenceSpace XRCPUDepthInformation XRCamera XRCompositionLayer XRCubeLayer XRCylinderLayer XRDOMOverlayState XRDepthInformation XREquirectLayer XRFrame \
  XRGPUBinding XRGPUSubImage XRHand XRHitTestResult XRHitTestSource XRInputSource XRInputSourceArray XRInputSourceEvent XRInputSourcesChangeEvent XRJointPose XRJointSpace \
  XRLayer XRLayerEvent XRLightEstimate XRLightProbe XRMediaBinding XRMesh XRMeshSet XRPlane XRPlaneSet XRPose XRProjectionLayer XRQuadLayer XRRay XRReferenceSpace \
  XRReferenceSpaceEvent XRRenderState XRRigidTransform XRSession XRSessionEvent XRSpace XRSubImage XRSystem XRTransientInputHitTestResult XRTransientInputHitTestSource \
  XRView XRViewerPose XRViewport XRVisibilityMaskChangeEvent XRWebGLBinding XRWebGLDepthInformation XRWebGLLayer XRWebGLSubImage XSLTProcessor addEventListener alert atob \
  blur btoa caches cancelAnimationFrame cancelIdleCallback captureEvents chrome clearInterval clearTimeout clientInformation close closed confirm console cookieStore \
  crashReport createImageBitmap credentialless crossOriginIsolated crypto customElements decodeURI decodeURIComponent defaultStatus defaultstatus devicePixelRatio \
  dispatchEvent document documentPictureInPicture dump encodeURI encodeURIComponent escape eval event external fence fetch fetchLater find focus frameElement frames \
  fullScreen getComputedStyle getDefaultComputedStyle getDigitalGoodsService getScreenDetails getSelection globalThis history indexedDB innerHeight innerWidth isFinite \
  isNaN isSecureContext launchQueue length localStorage location locationbar matchMedia maximize menubar minimize moveBy moveTo mozIndexedDB mozInnerScreenX \
  mozInnerScreenY mozNotification mozRTCIceCandidate mozRTCPeerConnection mozRTCSessionDescription name navigate navigation navigator netscape offscreenBuffering \
  onDOMActivate onDOMMouseScroll onMozMousePixelScroll onabort onafterprint onanimationcancel onanimationend onanimationiteration onanimationstart onappinstalled \
  onauxclick onbeforeinput onbeforeinstallprompt onbeforematch onbeforeprint onbeforetoggle onbeforeunload onbeforexrselect onbeginEvent onblur oncancel oncanplay \
  oncanplaythrough onchange onclick onclose oncommand oncompositionend oncompositionstart oncompositionupdate oncontentvisibilityautostatechange oncontextlost \
  oncontextmenu oncontextrestored oncopy oncuechange oncut ondblclick ondevicemotion ondeviceorientation ondeviceorientationabsolute ondrag ondragend ondragenter \
  ondragexit ondragleave ondragover ondragstart ondrop ondurationchange onelementgeometryupdate onemptied onencrypted onendEvent onended onenterpictureinpicture onerror \
  onfocus onfocusin onfocusout onformdata onfullscreenchange onfullscreenerror ongamepadconnected ongamepaddisconnected ongesturechange ongestureend ongesturestart \
  ongotpointercapture onhashchange oninput oninstallresult oninterest oninvalid onkeydown onkeypress onkeyup onlanguagechange onleavepictureinpicture onload onloadeddata \
  onloadedmetadata onloadstart onlocation onloseinterest onlostpointercapture onmessage onmessageerror onmousedown onmouseenter onmouseleave onmousemove onmouseout \
  onmouseover onmouseup onmousewheel onmozfullscreenchange onmozfullscreenerror onoffline ononline onorientationchange onpagehide onpagereveal onpageshow onpageswap \
  onpaint onpaste onpause onplay onplaying onpointercancel onpointerdown onpointerenter onpointerleave onpointermove onpointerout onpointerover onpointerrawupdate \
  onpointerup onpopstate onprogress onpromptaction onpromptdismiss onratechange onrejectionhandled onrepeatEvent onreset onresize onscroll onscrollend onscrollsnapchange \
  onscrollsnapchanging onsearch onsecuritypolicyviolation onseeked onseeking onselect onselectionchange onselectstart onslotchange onstalled onstorage onstream onsubmit \
  onsuspend ontimeupdate ontoggle ontouchcancel ontouchend ontouchforcechange ontouchmove ontouchstart ontrack ontransitioncancel ontransitionend ontransitionrun \
  ontransitionstart onunhandledrejection onunload onvalidationstatuschange onvolumechange onvrdisplayactivate onvrdisplayconnect onvrdisplaydeactivate \
  onvrdisplaydisconnect onvrdisplaypresentchange onwaiting onwaitingforkey onwebglcontextcreationerror onwebglcontextlost onwebglcontextrestored onwebkitanimationend \
  onwebkitanimationiteration onwebkitanimationstart onwebkitmouseforcechanged onwebkitmouseforcedown onwebkitmouseforceup onwebkitmouseforcewillbegin \
  onwebkittransitionend onwheel open openDatabase opener orientation origin originAgentCluster outerHeight outerWidth pageXOffset pageYOffset parent parseFloat parseInt \
  performance personalbar postMessage print prompt pushManager queryLocalFonts queueMicrotask releaseEvents removeEventListener reportError requestAnimationFrame \
  requestIdleCallback requestResize resizeBy resizeTo restore safari scheduler screen screenLeft screenTop screenX screenY scroll scrollBy scrollByLines scrollByPages \
  scrollMaxX scrollMaxY scrollTo scrollX scrollY scrollbars self sessionStorage setInterval setResizable setTimeout sharedStorage showDirectoryPicker showOpenFilePicker \
  showSaveFilePicker sidebar speechSynthesis status statusbar stop structuredClone styleMedia toolbar top trustedTypes undefined unescape updateCommands viewport \
  visualViewport webkit webkitAudioContext webkitCancelAnimationFrame webkitCancelRequestAnimationFrame webkitConvertPointFromNodeToPage webkitConvertPointFromPageToNode \
  webkitDirectoryEntrySync webkitDirectoryReaderSync webkitEntrySync webkitFileEntrySync webkitIDBVersionChangeEvent webkitIndexedDB webkitMediaStream \
  webkitPerformanceEntry webkitRTCPeerConnection webkitRequestAnimationFrame webkitRequestFileSystem webkitResolveLocalFileSystemURL webkitSpeechGrammar \
  webkitSpeechGrammarList webkitSpeechRecognition webkitSpeechRecognitionError webkitSpeechRecognitionEvent webkitURL when window "

/-- What lean-web's texts give the global object, and not all of the browsers have. -/
def lackingGlobals : String := "\
  AudioTrack AudioTrackList DedicatedWorkerGlobalScope EventListener External HTMLSelectedContentElement MimeType NodeRange NotRestoredReasonDetails NotRestoredReasons \
  Origin QuotaExceededError Sanitizer SharedWorkerGlobalScope VideoTrack VideoTrackList VisibilityStateEntry WorkerGlobalScope WorkerLocation WorkerNavigator \
  WorkletGlobalScope XPathNSResolver XSLTProcessor external oncontextlost oncontextrestored oncopy oncut onpaste "

end Facts.Names

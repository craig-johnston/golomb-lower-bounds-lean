import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21329 : Forces 13 101 8 [2,4,0,0,0,1,0,5,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21330 : Forces 13 101 8 [2,4,7,0,0,1,0,5,0,0,0,3] [] Required := by
  refine priced 10004 [(556,p 0xcb2c98941324e62268c41862083102),(555,p 0x6595494a0890730d24420c2104),(556,p 0x32caa4a504483986922106),(555,p 0xcaa992940f1ce61a2108)] ?_
  decide +kernel

theorem step21331 : Forces 13 101 8 [2,4,0,7,0,1,0,5,0,0,0,3] [] Required := by
  refine priced 9997 [(476,p 0xcb2c98941528e622414834618830c2),(119,p 0xcb2c96941324e61e314824418820c2),(357,p 0xcb2b94941324e61e314824418820c2),(238,p 0xcb2a92941120e61a314824418820c2),(715,p 0x2e5294)] ?_
  decide +kernel

theorem step21332 : Forces 13 101 8 [2,4,0,0,7,1,0,5,0,0,0,3] [] Required := by
  refine priced 10004 [(690,p 0xcb2c98941528e612729134618830c2),(344,p 0x6594c94a088e73091c318818c2),(345,p 0x65525290e18c4),(1035,p 0x325294)] ?_
  decide +kernel

theorem step21333 : Forces 13 101 8 [2,4,0,0,0,1,7,5,0,0,0,3] [] Required := by
  refine priced 9998 [(360,p 0xcb2c98940c49c624c5513c618830c2),(451,p 0xcb2a92940949c4a4c3cd24418820c2),(540,p 0x32ca64a5034b1c318818c2),(181,p 0x195494a448e18c4),(630,p 0x19294a1218c6)] ?_
  decide +kernel

theorem step21334 : Forces 13 101 8 [2,4,0,0,0,1,0,5,7,0,0,3] [] Required := by
  refine priced 10003 [(556,p 0xcb2629231482a51cc4cd34618830c2),(555,p 0xcb2629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48655 : Forces 13 101 9 [2,4,0,0,0,1,0,5,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48656 : Forces 13 101 9 [2,4,8,0,0,1,0,5,0,7,0,3] [] Required := by
  refine priced 10003 [(667,p 0x64c5a8c98941528e62278c41862083102),(666,p 0x19316a2a4a504483986922106)] ?_
  decide +kernel

theorem step48657 : Forces 13 101 9 [2,4,0,8,0,1,0,5,0,7,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98941528e622414834618820c2),(1,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step48658 : Forces 13 101 9 [2,4,0,0,8,1,0,5,0,7,0,3] [] Required := by
  refine priced 9997 [(588,p 0x64c5a8c98941528e612728f34618830c2),(588,p 0x64c5a8a94941120e60e728d24318818c2),(589,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step48659 : Forces 13 101 9 [2,4,0,0,0,1,8,5,0,7,0,3] [] Required := by
  refine priced 10006 [(233,p 0x64c5a8c98940c49c624c5513c618830c2),(232,p 0x64c5a8a94940949c4a4c3cd24418820c2),(698,p 0x3262d454a4a04a4e3cd24418820c2),(465,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step48660 : Forces 13 101 9 [2,4,0,0,0,1,0,5,8,7,0,3] [] Required := by
  refine priced 9999 [(57,p 0x64c5a862d231682a51cc54f34618830c2),(199,p 0x64c5a862d231682a51cc4cd34618830c2),(57,p 0x64c5a862d231682a51cc4cd34418820c2),(399,p 0x3262d431692641cc3cd24418820c2),(997,p 0x3262d42d692241cc34d24318818c2),(29,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step99266 : Forces 13 101 10 [2,4,0,0,0,1,0,5,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99267 : Forces 13 101 10 [2,4,9,0,0,1,0,5,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step165289 : Forces 13 101 11 [2,4,0,9,0,1,0,5,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165290 : Forces 13 101 11 [2,4,10,9,0,1,0,5,0,7,8,3] [] Required := by
  refine priced 10003 [(455,p 0x64c4a0a94731120a40c51862882942),(113,p 0xc98941324e6223148),(796,p 0xa94941120e61a3148),(113,p 0x264a50448398314a)] ?_
  decide +kernel

theorem step165291 : Forces 13 101 11 [2,4,0,9,10,1,0,5,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step165292 : Forces 13 101 11 [2,4,0,9,0,1,10,5,0,7,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step165293 : Forces 13 101 11 [2,4,0,9,0,1,0,5,10,7,8,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step99268 : Forces 13 101 10 [2,4,0,9,0,1,0,5,0,7,8,3] [] Required := by
  refine splitGap ?_ step165289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165290⟩, True.intro⟩, step165291⟩, True.intro⟩, step165292⟩, True.intro⟩, step165293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348573 : Forces 13 101 13 [2,4,0,0,9,1,0,5,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348574 : Forces 13 101 13 [2,4,12,0,9,1,0,5,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step348575 : Forces 13 101 13 [2,4,0,12,9,1,0,5,0,7,8,3] [] Required := by
  refine priced 10002 [(222,p 0x64c4a0a92730939441c834618830c2),(445,p 0x64c4a0a92730939441c834618828c2),(222,p 0x64c4a0990730839441c834618828c2)] ?_
  decide +kernel

theorem step348576 : Forces 13 101 13 [2,4,0,0,9,1,12,5,0,7,8,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step348577 : Forces 13 101 13 [2,4,0,0,9,1,0,5,12,7,8,3] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step252528 : Forces 13 101 12 [2,4,0,0,9,1,0,5,0,7,8,3] [] Required := by
  refine splitGap ?_ step348573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348574⟩, step348575⟩, True.intro⟩, True.intro⟩, step348576⟩, True.intro⟩, step348577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165294 : Forces 13 101 11 [2,4,0,0,9,1,0,5,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step252528
  decide +kernel

theorem step99269 : Forces 13 101 10 [2,4,0,0,9,1,0,5,0,7,8,3] [] Required := by
  refine advance 4 6 ?_ step165294
  decide +kernel

theorem step99270 : Forces 13 101 10 [2,4,0,0,0,1,9,5,0,7,8,3] [] Required := by
  refine collision 5 8 9 11 15 ?_
  decide +kernel

theorem step99271 : Forces 13 101 10 [2,4,0,0,0,1,0,5,9,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48661 : Forces 13 101 9 [2,4,0,0,0,1,0,5,0,7,8,3] [] Required := by
  refine splitGap ?_ step99266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99267⟩, step99268⟩, step99269⟩, True.intro⟩, step99270⟩, True.intro⟩, step99271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21335 : Forces 13 101 8 [2,4,0,0,0,1,0,5,0,7,0,3] [] Required := by
  refine splitGap ?_ step48655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48656⟩, step48657⟩, step48658⟩, True.intro⟩, step48659⟩, True.intro⟩, step48660⟩, True.intro⟩, step48661⟩, True.intro⟩
  decide +kernel

theorem step48662 : Forces 13 101 9 [2,4,0,0,0,1,0,5,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99272 : Forces 13 101 10 [2,4,8,0,0,1,0,5,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step99273 : Forces 13 101 10 [2,4,8,9,0,1,0,5,0,0,7,3] [] Required := by
  refine priced 10004 [(556,p 0x1964c4a099273111ca40c51862882942),(1666,p 0xca64a50447398314a),(1111,p 0x4a52)] ?_
  decide +kernel

theorem step99274 : Forces 13 101 10 [2,4,8,0,9,1,0,5,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99275 : Forces 13 101 10 [2,4,8,0,0,1,9,5,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99276 : Forces 13 101 10 [2,4,8,0,0,1,0,5,9,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step99277 : Forces 13 101 10 [2,4,8,0,0,1,0,5,0,9,7,3] [] Required := by
  refine priced 16 [(1,p 0xc98941324e62268c41862083102),(2,p 0x2a4a504483986922106)] ?_
  decide +kernel

theorem step48663 : Forces 13 101 9 [2,4,8,0,0,1,0,5,0,0,7,3] [] Required := by
  refine splitGap ?_ step99272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99273⟩, step99274⟩, True.intro⟩, step99275⟩, True.intro⟩, step99276⟩, step99277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99278 : Forces 13 101 10 [2,4,0,8,0,1,0,5,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99279 : Forces 13 101 10 [2,4,9,8,0,1,0,5,0,0,7,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step99280 : Forces 13 101 10 [2,4,0,8,9,1,0,5,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99281 : Forces 13 101 10 [2,4,0,8,0,1,9,5,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99282 : Forces 13 101 10 [2,4,0,8,0,1,0,5,9,0,7,3] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(416,p 0x19314916a41324e61e314824418820c2),(139,p 0xc94a49324e61e314824418820c2)] ?_
  decide +kernel

theorem step252529 : Forces 13 101 12 [2,4,0,8,0,1,0,5,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252530 : Forces 13 101 12 [2,4,11,8,0,1,0,5,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step252531 : Forces 13 101 12 [2,4,0,8,11,1,0,5,0,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step252532 : Forces 13 101 12 [2,4,0,8,0,1,11,5,0,9,7,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step252533 : Forces 13 101 12 [2,4,0,8,0,1,0,5,11,9,7,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step165295 : Forces 13 101 11 [2,4,0,8,0,1,0,5,0,9,7,3] [] Required := by
  refine splitGap ?_ step252529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252530⟩, True.intro⟩, step252531⟩, True.intro⟩, step252532⟩, True.intro⟩, step252533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99283 : Forces 13 101 10 [2,4,0,8,0,1,0,5,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step165295
  decide +kernel

theorem step48664 : Forces 13 101 9 [2,4,0,8,0,1,0,5,0,0,7,3] [] Required := by
  refine splitGap ?_ step99278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99279⟩, True.intro⟩, step99280⟩, True.intro⟩, step99281⟩, True.intro⟩, step99282⟩, step99283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48665 : Forces 13 101 9 [2,4,0,0,8,1,0,5,0,0,7,3] [] Required := by
  refine priced 10004 [(667,p 0x32c98941528e612729134618830c2),(666,p 0x194c94a078e73091c318818c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step48666 : Forces 13 101 9 [2,4,0,0,0,1,8,5,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44d24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step48667 : Forces 13 101 9 [2,4,0,0,0,1,0,5,8,0,7,3] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step99284 : Forces 13 101 10 [2,4,0,0,0,1,0,5,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99285 : Forces 13 101 10 [2,4,9,0,0,1,0,5,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step252534 : Forces 13 101 12 [2,4,0,9,0,1,0,5,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252535 : Forces 13 101 12 [2,4,11,9,0,1,0,5,0,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step252536 : Forces 13 101 12 [2,4,0,9,11,1,0,5,0,8,7,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step403602 : Forces 13 101 14 [2,4,0,9,0,1,11,5,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403603 : Forces 13 101 14 [2,4,13,9,0,1,11,5,0,8,7,3] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step403604 : Forces 13 101 14 [2,4,0,9,13,1,11,5,0,8,7,3] [] Required := by
  refine priced 4 [(1,p 0x2a525024318818c2)] ?_
  decide +kernel

theorem step403605 : Forces 13 101 14 [2,4,0,9,0,1,11,5,13,8,7,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step348578 : Forces 13 101 13 [2,4,0,9,0,1,11,5,0,8,7,3] [] Required := by
  refine splitGap ?_ step403602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403603⟩, True.intro⟩, step403604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252537 : Forces 13 101 12 [2,4,0,9,0,1,11,5,0,8,7,3] [] Required := by
  refine advance 5 7 ?_ step348578
  decide +kernel

theorem step252538 : Forces 13 101 12 [2,4,0,9,0,1,0,5,11,8,7,3] [] Required := by
  refine priced 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165296 : Forces 13 101 11 [2,4,0,9,0,1,0,5,0,8,7,3] [] Required := by
  refine splitGap ?_ step252534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252535⟩, True.intro⟩, step252536⟩, True.intro⟩, step252537⟩, True.intro⟩, step252538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99286 : Forces 13 101 10 [2,4,0,9,0,1,0,5,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step165296
  decide +kernel

theorem step99287 : Forces 13 101 10 [2,4,0,0,9,1,0,5,0,8,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99288 : Forces 13 101 10 [2,4,0,0,0,1,9,5,0,8,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99289 : Forces 13 101 10 [2,4,0,0,0,1,0,5,9,8,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48668 : Forces 13 101 9 [2,4,0,0,0,1,0,5,0,8,7,3] [] Required := by
  refine splitGap ?_ step99284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99285⟩, step99286⟩, step99287⟩, True.intro⟩, step99288⟩, True.intro⟩, step99289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21336 : Forces 13 101 8 [2,4,0,0,0,1,0,5,0,0,7,3] [] Required := by
  refine splitGap ?_ step48662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48663⟩, step48664⟩, step48665⟩, True.intro⟩, step48666⟩, True.intro⟩, step48667⟩, step48668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9886 : Forces 13 101 7 [2,4,0,0,0,1,0,5,0,0,0,3] [] Required := by
  refine splitGap ?_ step21329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21330⟩, step21331⟩, step21332⟩, True.intro⟩, step21333⟩, True.intro⟩, step21334⟩, step21335⟩, step21336⟩, True.intro⟩
  decide +kernel

theorem step3908 : Forces 13 101 6 [2,4,0,0,0,1,0,5,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step9886
  decide +kernel

theorem step21337 : Forces 13 101 8 [2,4,0,0,0,1,0,0,5,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21338 : Forces 13 101 8 [2,4,7,0,0,1,0,0,5,0,0,3] [] Required := by
  refine priced 10002 [(76,p 0xcb2629265528e62678c41862083102),(227,p 0xcb262925d324e61e68c41862083102),(379,p 0xcb2629255324e61e68841842082102),(303,p 0xcb262924d320e61e68841842082102),(682,p 0x32b94a4933c73986922106),(833,p 0x3252944cf1ce61a2108)] ?_
  decide +kernel

theorem step21339 : Forces 13 101 8 [2,4,0,7,0,1,0,0,5,0,0,3] [] Required := by
  refine priced 9999 [(476,p 0xcb2629265528e622394834618830c2),(80,p 0xcb262925d324e61e394824418820c2),(238,p 0xcb2629255324e61e394824418820c2),(39,p 0xcb2629255324e61e314824418820c2),(40,p 0xcb2629255320e61e314824418820c2),(238,p 0xcb262924d320e61e314824418820c2),(40,p 0xcb262924d320e61a314824418820c2),(39,p 0xcb262924cf1ce61a314824418820c2)] ?_
  decide +kernel

theorem step21340 : Forces 13 101 8 [2,4,0,0,7,1,0,0,5,0,0,3] [] Required := by
  refine priced 10003 [(586,p 0xcb2629265524e612728f34618830c2),(135,p 0xcb2629265524e612728f34518828c2),(450,p 0xcb262924d11ce60e728b1c318818c2),(90,p 0x3252943c739839ca1c318818c2)] ?_
  decide +kernel

theorem step21341 : Forces 13 101 8 [2,4,0,0,0,1,7,0,5,0,0,3] [] Required := by
  refine priced 10003 [(105,p 0xcb2629264c41c620c5533c718838c2),(106,p 0xcb2629264a41c520c4cf3c718830c2),(736,p 0xcb262924c941c4a0c3cd24418820c2),(421,p 0xcb262924c941c420c3cd24418818c2),(211,p 0x32529418a50e18c4)] ?_
  decide +kernel

theorem step21342 : Forces 13 101 8 [2,4,0,0,0,1,0,7,5,0,0,3] [] Required := by
  refine priced 10003 [(556,p 0xcb2629231482a51cc4cd34618830c2),(555,p 0xcb2629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step21343 : Forces 13 101 8 [2,4,0,0,0,1,0,0,5,7,0,3] [] Required := by
  refine priced 10000 [(93,p 0xc98b50c5a4cb261cc54f34618830c2),(233,p 0xc98b50c5a4caa51cc4cf34618828c2),(497,p 0xc98b50c5a4aa641cc3cd24418820c2),(295,p 0xc98b50c5a4aa239cc3cd24418818c2),(155,p 0xc98b50c5a49a239cc3cd24418818c2),(171,p 0xc98b50c5a49a239cc3cb24418818c2),(78,p 0x64c5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step48669 : Forces 13 101 9 [2,4,0,0,0,1,0,0,5,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48670 : Forces 13 101 9 [2,4,8,0,0,1,0,0,5,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x32629255324e61e68c41842082102),(1,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step48671 : Forces 13 101 9 [2,4,0,8,0,1,0,0,5,0,7,3] [] Required := by
  refine priced 42 [(2,p 0x32629265528e622394834618830c2),(1,p 0x32629255324e61e394824418820c2),(1,p 0x32629255324e61e314824418820c2),(1,p 0x3262924d120e61e314824418820c2)] ?_
  decide +kernel

theorem step48672 : Forces 13 101 9 [2,4,0,0,8,1,0,0,5,0,7,3] [] Required := by
  refine priced 9997 [(588,p 0x32629265528e612728f34618830c2),(588,p 0x3262924d120e60e728d24318818c2),(589,p 0x18c6)] ?_
  decide +kernel

theorem step48673 : Forces 13 101 9 [2,4,0,0,0,1,8,0,5,0,7,3] [] Required := by
  refine priced 40 [(1,p 0x32629254941c4a0c44f34418820c2),(1,p 0x32629254941c4a0c44f24418820c2),(4,p 0x3262924c941c4a0c3cd24418820c2),(2,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step48674 : Forces 13 101 9 [2,4,0,0,0,1,0,8,5,0,7,3] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48675 : Forces 13 101 9 [2,4,0,0,0,1,0,0,5,8,7,3] [] Required := by
  refine priced 40 [(3,p 0xca649cc3cd24418820c2),(1,p 0x9a641cc3cd24418820c2),(4,p 0x99e39cc3cd24318818c2)] ?_
  decide +kernel

theorem step21344 : Forces 13 101 8 [2,4,0,0,0,1,0,0,5,0,7,3] [] Required := by
  refine splitGap ?_ step48669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48670⟩, step48671⟩, step48672⟩, True.intro⟩, step48673⟩, step48674⟩, True.intro⟩, step48675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9887 : Forces 13 101 7 [2,4,0,0,0,1,0,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step21337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21338⟩, step21339⟩, step21340⟩, True.intro⟩, step21341⟩, step21342⟩, True.intro⟩, step21343⟩, step21344⟩, True.intro⟩
  decide +kernel

theorem step3909 : Forces 13 101 6 [2,4,0,0,0,1,0,0,5,0,0,3] [] Required := by
  refine advance 0 2 ?_ step9887
  decide +kernel

theorem step21345 : Forces 13 101 8 [2,4,0,0,0,1,0,0,0,5,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21346 : Forces 13 101 8 [2,4,7,0,0,1,0,0,0,5,0,3] [] Required := by
  refine priced 73 [(2,p 0xc98b51965528e62278c41862083102),(2,p 0xc98b51955120e61e68841842082102),(5,p 0xc98b51755120e61e68841842082102),(2,p 0xc98b5154d120e61e2108),(3,p 0xc98b51544f1ce61a2108)] ?_
  decide +kernel

theorem step21347 : Forces 13 101 8 [2,4,0,7,0,1,0,0,0,5,0,3] [] Required := by
  refine priced 10000 [(87,p 0xc98b51965930e62641483c618830c2),(87,p 0xc98b51965528e622414834618830c2),(869,p 0xc98b51955120e61e394824418820c2),(87,p 0xc98b51955120e61e314824418820c2),(348,p 0xc98b51755120e61e314824418820c2),(783,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21348 : Forces 13 101 8 [2,4,0,0,7,1,0,0,0,5,0,3] [] Required := by
  refine priced 10004 [(68,p 0xc98b51965528e612728f34618830c2),(256,p 0xc98b51965324e610728f34618830c2),(68,p 0xc98b51965324e610728d34618830c2),(703,p 0xc98b51955120e60e728d24318818c2),(500,p 0xc98b5154d120e60e728d24318818c2),(162,p 0x64c5a89a278e73091c318818c2)] ?_
  decide +kernel

theorem step21349 : Forces 13 101 8 [2,4,0,0,0,1,7,0,0,5,0,3] [] Required := by
  refine priced 9999 [(357,p 0xc98b51954a41c4a0c44f24418820c2),(714,p 0xc98b51954941c420c3cf24418820c2),(447,p 0xc98b51544841c420c3cb24418818c2),(268,p 0xc98b51544841c420c3cb1c318818c2),(178,p 0x64c5a8aa2420e3491c318818c2)] ?_
  decide +kernel

theorem step48676 : Forces 13 101 9 [2,4,0,0,0,1,0,7,0,5,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48677 : Forces 13 101 9 [2,4,8,0,0,1,0,7,0,5,0,3] [] Required := by
  refine priced 10000 [(381,p 0x64c5a8c98941528e62278c41862083102),(594,p 0x64c5a8c94941120e61e68841842082102),(127,p 0x64c5a8a92941120e61e68841842082102),(381,p 0x64c5a8a92941120e61a2108),(339,p 0x19316a12948f1ce61a2108)] ?_
  decide +kernel

theorem step48678 : Forces 13 101 9 [2,4,0,8,0,1,0,7,0,5,0,3] [] Required := by
  refine priced 9998 [(347,p 0x64c5a8c98941528e622414834618830c2),(139,p 0x64c5a8c98941528e622394824418820c2),(833,p 0x64c5a8b94941120e61e314824418820c2),(70,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step48679 : Forces 13 101 9 [2,4,0,0,8,1,0,7,0,5,0,3] [] Required := by
  refine priced 9997 [(588,p 0x64c5a8c98941528e612728f34618830c2),(588,p 0x64c5a8a94941120e60e728d24318818c2),(589,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step48680 : Forces 13 101 9 [2,4,0,0,0,1,8,7,0,5,0,3] [] Required := by
  refine priced 10003 [(435,p 0x64c5a8c98940c49c624c4d13c618830c2),(435,p 0x19316a2a4a503cd24418820c2),(434,p 0x19316a2a4a5034924318818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step48681 : Forces 13 101 9 [2,4,0,0,0,1,0,7,8,5,0,3] [] Required := by
  refine priced 9999 [(57,p 0x64c5a862d231682a51cc54f34618830c2),(199,p 0x64c5a862d231682a51cc4cd34618830c2),(57,p 0x64c5a862d231682a51cc4cd34418820c2),(399,p 0x3262d431692641cc3cd24418820c2),(997,p 0x3262d42d692241cc34d24318818c2),(29,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step99290 : Forces 13 101 10 [2,4,0,0,0,1,0,7,0,5,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99291 : Forces 13 101 10 [2,4,9,0,0,1,0,7,0,5,8,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step165297 : Forces 13 101 11 [2,4,0,9,0,1,0,7,0,5,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165298 : Forces 13 101 11 [2,4,10,9,0,1,0,7,0,5,8,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step165299 : Forces 13 101 11 [2,4,0,9,10,1,0,7,0,5,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step165300 : Forces 13 101 11 [2,4,0,9,0,1,10,7,0,5,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step165301 : Forces 13 101 11 [2,4,0,9,0,1,0,7,10,5,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99292 : Forces 13 101 10 [2,4,0,9,0,1,0,7,0,5,8,3] [] Required := by
  refine splitGap ?_ step165297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165298⟩, True.intro⟩, step165299⟩, True.intro⟩, step165300⟩, True.intro⟩, step165301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348579 : Forces 13 101 13 [2,4,0,0,9,1,0,7,0,5,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348580 : Forces 13 101 13 [2,4,12,0,9,1,0,7,0,5,8,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step348581 : Forces 13 101 13 [2,4,0,12,9,1,0,7,0,5,8,3] [] Required := by
  refine priced 125 [(8,p 0x64c4a0a94730939441c834618830c2),(2,p 0x64c4a0990730839439c834618830c2),(1,p 0x2a4a5044839839ca24418818c2)] ?_
  decide +kernel

theorem step348582 : Forces 13 101 13 [2,4,0,0,9,1,12,7,0,5,8,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step348583 : Forces 13 101 13 [2,4,0,0,9,1,0,7,12,5,8,3] [] Required := by
  refine priced 10002 [(513,p 0x1524e610728f34618830c2),(769,p 0x1120e60e728d1c318818c2),(513,p 0x78e730b1c318818c2)] ?_
  decide +kernel

theorem step252539 : Forces 13 101 12 [2,4,0,0,9,1,0,7,0,5,8,3] [] Required := by
  refine splitGap ?_ step348579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348580⟩, step348581⟩, True.intro⟩, True.intro⟩, step348582⟩, True.intro⟩, step348583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165302 : Forces 13 101 11 [2,4,0,0,9,1,0,7,0,5,8,3] [] Required := by
  refine advance 10 12 ?_ step252539
  decide +kernel

theorem step99293 : Forces 13 101 10 [2,4,0,0,9,1,0,7,0,5,8,3] [] Required := by
  refine advance 4 6 ?_ step165302
  decide +kernel

theorem step99294 : Forces 13 101 10 [2,4,0,0,0,1,9,7,0,5,8,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step99295 : Forces 13 101 10 [2,4,0,0,0,1,0,7,9,5,8,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step48682 : Forces 13 101 9 [2,4,0,0,0,1,0,7,0,5,8,3] [] Required := by
  refine splitGap ?_ step99290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99291⟩, step99292⟩, step99293⟩, True.intro⟩, step99294⟩, True.intro⟩, step99295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21350 : Forces 13 101 8 [2,4,0,0,0,1,0,7,0,5,0,3] [] Required := by
  refine splitGap ?_ step48676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48677⟩, step48678⟩, step48679⟩, True.intro⟩, step48680⟩, True.intro⟩, step48681⟩, True.intro⟩, step48682⟩, True.intro⟩
  decide +kernel

theorem step21351 : Forces 13 101 8 [2,4,0,0,0,1,0,0,7,5,0,3] [] Required := by
  refine priced 10000 [(93,p 0xc98b50c5a4cb261cc54f34618830c2),(233,p 0xc98b50c5a4caa51cc4cf34618828c2),(497,p 0xc98b50c5a4aa641cc3cd24418820c2),(295,p 0xc98b50c5a4aa239cc3cd24418818c2),(155,p 0xc98b50c5a49a239cc3cd24418818c2),(171,p 0xc98b50c5a49a239cc3cb24418818c2),(78,p 0x64c5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step48683 : Forces 13 101 9 [2,4,0,0,0,1,0,0,0,5,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48684 : Forces 13 101 9 [2,4,8,0,0,1,0,0,0,5,7,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step48685 : Forces 13 101 9 [2,4,0,8,0,1,0,0,0,5,7,3] [] Required := by
  refine priced 10 [(1,p 0x1955120e61e314824418820c2),(1,p 0x174d120e61e314824318818c2)] ?_
  decide +kernel

theorem step48686 : Forces 13 101 9 [2,4,0,0,8,1,0,0,0,5,7,3] [] Required := by
  refine priced 10003 [(167,p 0x1965324e610728f34618830c2),(1083,p 0x1955120e60e728d24418818c2),(583,p 0x154d120e60e728d24318818c2),(84,p 0x9a278e73091c318818c2)] ?_
  decide +kernel

theorem step48687 : Forces 13 101 9 [2,4,0,0,0,1,8,0,0,5,7,3] [] Required := by
  refine priced 10001 [(152,p 0x1954941c4a0c44f24418820c2),(757,p 0x194c941c420c3cd24418820c2),(909,p 0x174c841c420c3cd24318818c2),(303,p 0x1544841c420c3491c318818c2),(455,p 0x84202108)] ?_
  decide +kernel

theorem step99296 : Forces 13 101 10 [2,4,0,0,0,1,0,8,0,5,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99297 : Forces 13 101 10 [2,4,9,0,0,1,0,8,0,5,7,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step252540 : Forces 13 101 12 [2,4,0,9,0,1,0,8,0,5,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252541 : Forces 13 101 12 [2,4,11,9,0,1,0,8,0,5,7,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step252542 : Forces 13 101 12 [2,4,0,9,11,1,0,8,0,5,7,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step252543 : Forces 13 101 12 [2,4,0,9,0,1,11,8,0,5,7,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step252544 : Forces 13 101 12 [2,4,0,9,0,1,0,8,11,5,7,3] [] Required := by
  refine priced 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165303 : Forces 13 101 11 [2,4,0,9,0,1,0,8,0,5,7,3] [] Required := by
  refine splitGap ?_ step252540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252541⟩, True.intro⟩, step252542⟩, True.intro⟩, step252543⟩, True.intro⟩, step252544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99298 : Forces 13 101 10 [2,4,0,9,0,1,0,8,0,5,7,3] [] Required := by
  refine advance 10 12 ?_ step165303
  decide +kernel

theorem step99299 : Forces 13 101 10 [2,4,0,0,9,1,0,8,0,5,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99300 : Forces 13 101 10 [2,4,0,0,0,1,9,8,0,5,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99301 : Forces 13 101 10 [2,4,0,0,0,1,0,8,9,5,7,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48688 : Forces 13 101 9 [2,4,0,0,0,1,0,8,0,5,7,3] [] Required := by
  refine splitGap ?_ step99296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99297⟩, step99298⟩, step99299⟩, True.intro⟩, step99300⟩, True.intro⟩, step99301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48689 : Forces 13 101 9 [2,4,0,0,0,1,0,0,8,5,7,3] [] Required := by
  refine priced 40 [(3,p 0xca649cc3cd24418820c2),(1,p 0x9a641cc3cd24418820c2),(4,p 0x99e39cc3cd24318818c2)] ?_
  decide +kernel

theorem step21352 : Forces 13 101 8 [2,4,0,0,0,1,0,0,0,5,7,3] [] Required := by
  refine splitGap ?_ step48683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48684⟩, step48685⟩, step48686⟩, True.intro⟩, step48687⟩, step48688⟩, step48689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9888 : Forces 13 101 7 [2,4,0,0,0,1,0,0,0,5,0,3] [] Required := by
  refine splitGap ?_ step21345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21346⟩, step21347⟩, step21348⟩, True.intro⟩, step21349⟩, step21350⟩, step21351⟩, True.intro⟩, step21352⟩, True.intro⟩
  decide +kernel

theorem step3910 : Forces 13 101 6 [2,4,0,0,0,1,0,0,0,5,0,3] [] Required := by
  refine advance 0 2 ?_ step9888
  decide +kernel

theorem step21353 : Forces 13 101 8 [2,4,0,0,0,1,0,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21354 : Forces 13 101 8 [2,4,7,0,0,1,0,0,0,0,5,3] [] Required := by
  refine priced 2 [(1,p 0x174d33c73986922106)] ?_
  decide +kernel

end Pure13L101

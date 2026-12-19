import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5322 : Forces 13 101 7 [1,0,0,0,0,2,0,4,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step58235 : Forces 13 101 10 [1,6,0,0,0,2,0,4,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110521 : Forces 13 101 11 [1,6,9,0,0,2,0,4,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step177547 : Forces 13 101 12 [1,6,9,10,0,2,0,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step177548 : Forces 13 101 12 [1,6,9,10,11,2,0,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step177549 : Forces 13 101 12 [1,6,9,10,0,2,11,4,0,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step177550 : Forces 13 101 12 [1,6,9,10,0,2,0,4,11,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step177551 : Forces 13 101 12 [1,6,9,10,0,2,0,4,0,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step110522 : Forces 13 101 11 [1,6,9,10,0,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step177547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177548⟩, True.intro⟩, step177549⟩, True.intro⟩, step177550⟩, step177551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177552 : Forces 13 101 12 [1,6,9,0,10,2,0,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step177553 : Forces 13 101 12 [1,6,9,11,10,2,0,4,0,0,5,3] [] Required := by
  refine priced 10000 [(411,p 0xcb2625054939841ca),(222,p 0xcb262504c939841ca),(126,p 0xcb25a504c839841ca),(159,p 0xcae52504c839841ca),(601,p 0x65325282241cc),(32,p 0x194c94a041ce),(31,p 0x5494a441ce)] ?_
  decide +kernel

theorem step177554 : Forces 13 101 12 [1,6,9,0,10,2,11,4,0,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step177555 : Forces 13 101 12 [1,6,9,0,10,2,0,4,11,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step177556 : Forces 13 101 12 [1,6,9,0,10,2,0,4,0,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step110523 : Forces 13 101 11 [1,6,9,0,10,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step177552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177553⟩, True.intro⟩, True.intro⟩, step177554⟩, True.intro⟩, step177555⟩, step177556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110524 : Forces 13 101 11 [1,6,9,0,0,2,10,4,0,0,5,3] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step177557 : Forces 13 101 12 [1,6,9,0,0,2,0,4,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step265447 : Forces 13 101 13 [1,6,9,11,0,2,0,4,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265448 : Forces 13 101 13 [1,6,9,11,12,2,0,4,10,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step265449 : Forces 13 101 13 [1,6,9,11,0,2,12,4,10,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265450 : Forces 13 101 13 [1,6,9,11,0,2,0,4,10,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step177558 : Forces 13 101 12 [1,6,9,11,0,2,0,4,10,0,5,3] [] Required := by
  refine splitGap ?_ step265447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265448⟩, True.intro⟩, step265449⟩, True.intro⟩, True.intro⟩, step265450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265451 : Forces 13 101 13 [1,6,9,0,11,2,0,4,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step265452 : Forces 13 101 13 [1,6,9,12,11,2,0,4,10,0,5,3] [] Required := by
  refine priced 10003 [(303,p 0xc98a48c520992730939439c8),(758,p 0x64c52462904c939841ca),(454,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step265453 : Forces 13 101 13 [1,6,9,0,11,2,12,4,10,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265454 : Forces 13 101 13 [1,6,9,0,11,2,0,4,10,12,5,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step177559 : Forces 13 101 12 [1,6,9,0,11,2,0,4,10,0,5,3] [] Required := by
  refine splitGap ?_ step265451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265452⟩, True.intro⟩, True.intro⟩, step265453⟩, True.intro⟩, True.intro⟩, step265454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177560 : Forces 13 101 12 [1,6,9,0,0,2,11,4,10,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step177561 : Forces 13 101 12 [1,6,9,0,0,2,0,4,10,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step110525 : Forces 13 101 11 [1,6,9,0,0,2,0,4,10,0,5,3] [] Required := by
  refine splitGap ?_ step177557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177558⟩, step177559⟩, True.intro⟩, step177560⟩, True.intro⟩, True.intro⟩, step177561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110526 : Forces 13 101 11 [1,6,9,0,0,2,0,4,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step58236 : Forces 13 101 10 [1,6,9,0,0,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step110521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110522⟩, step110523⟩, True.intro⟩, step110524⟩, True.intro⟩, step110525⟩, step110526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110527 : Forces 13 101 11 [1,6,0,9,0,2,0,4,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177562 : Forces 13 101 12 [1,6,10,9,0,2,0,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step177563 : Forces 13 101 12 [1,6,10,9,11,2,0,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step177564 : Forces 13 101 12 [1,6,10,9,0,2,11,4,0,0,5,3] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step265455 : Forces 13 101 13 [1,6,10,9,0,2,0,4,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265456 : Forces 13 101 13 [1,6,10,9,12,2,0,4,11,0,5,3] [] Required := by
  refine priced 10003 [(303,p 0xc98a48c520992730939439c8),(758,p 0x64c52462904c939841ca),(454,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step265457 : Forces 13 101 13 [1,6,10,9,0,2,12,4,11,0,5,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step265458 : Forces 13 101 13 [1,6,10,9,0,2,0,4,11,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step177565 : Forces 13 101 12 [1,6,10,9,0,2,0,4,11,0,5,3] [] Required := by
  refine splitGap ?_ step265455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265456⟩, True.intro⟩, step265457⟩, True.intro⟩, True.intro⟩, step265458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177566 : Forces 13 101 12 [1,6,10,9,0,2,0,4,0,11,5,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step110528 : Forces 13 101 11 [1,6,10,9,0,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step177562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177563⟩, True.intro⟩, step177564⟩, True.intro⟩, step177565⟩, step177566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110529 : Forces 13 101 11 [1,6,0,9,10,2,0,4,0,0,5,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step177567 : Forces 13 101 12 [1,6,0,9,0,2,10,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step177568 : Forces 13 101 12 [1,6,11,9,0,2,10,4,0,0,5,3] [] Required := by
  refine priced 4 [(1,p 0x194c94a0314a),(1,p 0x154c94a0314a)] ?_
  decide +kernel

theorem step177569 : Forces 13 101 12 [1,6,0,9,11,2,10,4,0,0,5,3] [] Required := by
  refine priced 9998 [(769,p 0x32c98940949c4a4c34618830c2),(769,p 0x5c94a418c6),(1539,p 0x2a4a52)] ?_
  decide +kernel

theorem step177570 : Forces 13 101 12 [1,6,0,9,0,2,10,4,11,0,5,3] [] Required := by
  refine priced 10002 [(139,p 0xc98a48c520528e294626414834618830c2),(972,p 0x326292294822314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step177571 : Forces 13 101 12 [1,6,0,9,0,2,10,4,0,11,5,3] [] Required := by
  refine collision 5 8 9 11 16 ?_
  decide +kernel

theorem step110530 : Forces 13 101 11 [1,6,0,9,0,2,10,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step177567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177568⟩, True.intro⟩, step177569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177570⟩, step177571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177572 : Forces 13 101 12 [1,6,0,9,0,2,0,4,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265459 : Forces 13 101 13 [1,6,11,9,0,2,0,4,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265460 : Forces 13 101 13 [1,6,11,9,12,2,0,4,10,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step265461 : Forces 13 101 13 [1,6,11,9,0,2,12,4,10,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265462 : Forces 13 101 13 [1,6,11,9,0,2,0,4,10,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step177573 : Forces 13 101 12 [1,6,11,9,0,2,0,4,10,0,5,3] [] Required := by
  refine splitGap ?_ step265459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265460⟩, True.intro⟩, step265461⟩, True.intro⟩, True.intro⟩, step265462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177574 : Forces 13 101 12 [1,6,0,9,11,2,0,4,10,0,5,3] [] Required := by
  refine priced 9997 [(345,p 0xc98a48c520a94730939441c834618830c2),(86,p 0x64c52462904c939841ca34618830c2),(603,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step177575 : Forces 13 101 12 [1,6,0,9,0,2,11,4,10,0,5,3] [] Required := by
  refine priced 10002 [(139,p 0xc98a48c520528e294626414834618830c2),(972,p 0x326292294822314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step177576 : Forces 13 101 12 [1,6,0,9,0,2,0,4,10,11,5,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110531 : Forces 13 101 11 [1,6,0,9,0,2,0,4,10,0,5,3] [] Required := by
  refine splitGap ?_ step177572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177573⟩, True.intro⟩, step177574⟩, True.intro⟩, step177575⟩, True.intro⟩, True.intro⟩, step177576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177577 : Forces 13 101 12 [1,6,0,9,0,2,0,4,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177578 : Forces 13 101 12 [1,6,11,9,0,2,0,4,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step265463 : Forces 13 101 13 [1,6,0,9,11,2,0,4,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265464 : Forces 13 101 13 [1,6,12,9,11,2,0,4,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step265465 : Forces 13 101 13 [1,6,0,9,11,2,12,4,0,10,5,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step265466 : Forces 13 101 13 [1,6,0,9,11,2,0,4,12,10,5,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step177579 : Forces 13 101 12 [1,6,0,9,11,2,0,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step265463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265465⟩, True.intro⟩, step265466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177580 : Forces 13 101 12 [1,6,0,9,0,2,11,4,0,10,5,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step177581 : Forces 13 101 12 [1,6,0,9,0,2,0,4,11,10,5,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step110532 : Forces 13 101 11 [1,6,0,9,0,2,0,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step177577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177578⟩, True.intro⟩, step177579⟩, True.intro⟩, step177580⟩, True.intro⟩, step177581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58237 : Forces 13 101 10 [1,6,0,9,0,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step110527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110528⟩, True.intro⟩, step110529⟩, True.intro⟩, step110530⟩, True.intro⟩, step110531⟩, step110532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110533 : Forces 13 101 11 [1,6,0,0,9,2,0,4,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265467 : Forces 13 101 13 [1,6,10,0,9,2,0,4,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step265468 : Forces 13 101 13 [1,6,10,12,9,2,0,4,0,0,5,3] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step265469 : Forces 13 101 13 [1,6,10,0,9,2,12,4,0,0,5,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step265470 : Forces 13 101 13 [1,6,10,0,9,2,0,4,12,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step265471 : Forces 13 101 13 [1,6,10,0,9,2,0,4,0,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step177582 : Forces 13 101 12 [1,6,10,0,9,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step265467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265468⟩, True.intro⟩, True.intro⟩, step265469⟩, True.intro⟩, step265470⟩, step265471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110534 : Forces 13 101 11 [1,6,10,0,9,2,0,4,0,0,5,3] [] Required := by
  refine advance 4 6 ?_ step177582
  decide +kernel

theorem step110535 : Forces 13 101 11 [1,6,0,10,9,2,0,4,0,0,5,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step110536 : Forces 13 101 11 [1,6,0,0,9,2,10,4,0,0,5,3] [] Required := by
  refine priced 10006 [(139,p 0x1964c4a0624e312616929344718838c2),(139,p 0x1964c4a0624e2d2612929344718838c2),(139,p 0x1964c4a0624e2d261292933c618830c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step265472 : Forces 13 101 13 [1,6,0,0,9,2,0,4,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step355279 : Forces 13 101 14 [1,6,12,0,9,2,0,4,10,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355280 : Forces 13 101 14 [1,6,12,13,9,2,0,4,10,0,5,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355281 : Forces 13 101 14 [1,6,12,0,9,2,13,4,10,0,5,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step355282 : Forces 13 101 14 [1,6,12,0,9,2,0,4,10,13,5,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step265473 : Forces 13 101 13 [1,6,12,0,9,2,0,4,10,0,5,3] [] Required := by
  refine splitGap ?_ step355279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355280⟩, True.intro⟩, True.intro⟩, step355281⟩, True.intro⟩, True.intro⟩, step355282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265474 : Forces 13 101 13 [1,6,0,12,9,2,0,4,10,0,5,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834618830c2),(2,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step265475 : Forces 13 101 13 [1,6,0,0,9,2,12,4,10,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265476 : Forces 13 101 13 [1,6,0,0,9,2,0,4,10,12,5,3] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step177583 : Forces 13 101 12 [1,6,0,0,9,2,0,4,10,0,5,3] [] Required := by
  refine splitGap ?_ step265472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265473⟩, step265474⟩, True.intro⟩, True.intro⟩, step265475⟩, True.intro⟩, True.intro⟩, step265476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110537 : Forces 13 101 11 [1,6,0,0,9,2,0,4,10,0,5,3] [] Required := by
  refine advance 4 6 ?_ step177583
  decide +kernel

theorem step265477 : Forces 13 101 13 [1,6,0,0,9,2,0,4,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265478 : Forces 13 101 13 [1,6,12,0,9,2,0,4,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355283 : Forces 13 101 14 [1,6,0,12,9,2,0,4,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step406988 : Forces 13 101 15 [1,6,13,12,9,2,0,4,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step406989 : Forces 13 101 15 [1,6,13,12,9,2,14,4,0,10,5,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step406990 : Forces 13 101 15 [1,6,13,12,9,2,0,4,14,10,5,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step355284 : Forces 13 101 14 [1,6,13,12,9,2,0,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step406988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406989⟩, True.intro⟩, step406990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355285 : Forces 13 101 14 [1,6,0,12,9,2,13,4,0,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step355286 : Forces 13 101 14 [1,6,0,12,9,2,0,4,13,10,5,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step265479 : Forces 13 101 13 [1,6,0,12,9,2,0,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step355283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355285⟩, True.intro⟩, step355286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265480 : Forces 13 101 13 [1,6,0,0,9,2,12,4,0,10,5,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step265481 : Forces 13 101 13 [1,6,0,0,9,2,0,4,12,10,5,3] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step177584 : Forces 13 101 12 [1,6,0,0,9,2,0,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step265477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265478⟩, step265479⟩, True.intro⟩, True.intro⟩, step265480⟩, True.intro⟩, step265481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110538 : Forces 13 101 11 [1,6,0,0,9,2,0,4,0,10,5,3] [] Required := by
  refine advance 4 6 ?_ step177584
  decide +kernel

theorem step58238 : Forces 13 101 10 [1,6,0,0,9,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step110533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110534⟩, step110535⟩, True.intro⟩, True.intro⟩, step110536⟩, True.intro⟩, step110537⟩, step110538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58239 : Forces 13 101 10 [1,6,0,0,0,2,9,4,0,0,5,3] [] Required := by
  refine priced 10000 [(476,p 0x32c98940c49c624c4d13c618830c2),(159,p 0xca64a503cd24318818c2),(794,p 0xca64a5034924318818c2)] ?_
  decide +kernel

theorem step110539 : Forces 13 101 11 [1,6,0,0,0,2,0,4,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step177585 : Forces 13 101 12 [1,6,10,0,0,2,0,4,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step265482 : Forces 13 101 13 [1,6,10,11,0,2,0,4,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265483 : Forces 13 101 13 [1,6,10,11,12,2,0,4,9,0,5,3] [] Required := by
  refine priced 10003 [(303,p 0xc98a48c520992730939439c8),(758,p 0x64c52462904c939841ca),(454,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step265484 : Forces 13 101 13 [1,6,10,11,0,2,12,4,9,0,5,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step265485 : Forces 13 101 13 [1,6,10,11,0,2,0,4,9,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step177586 : Forces 13 101 12 [1,6,10,11,0,2,0,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step265482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265483⟩, True.intro⟩, step265484⟩, True.intro⟩, True.intro⟩, step265485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177587 : Forces 13 101 12 [1,6,10,0,11,2,0,4,9,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step177588 : Forces 13 101 12 [1,6,10,0,0,2,11,4,9,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step177589 : Forces 13 101 12 [1,6,10,0,0,2,0,4,9,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step110540 : Forces 13 101 11 [1,6,10,0,0,2,0,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step177585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177586⟩, step177587⟩, True.intro⟩, step177588⟩, True.intro⟩, True.intro⟩, step177589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177590 : Forces 13 101 12 [1,6,0,10,0,2,0,4,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265486 : Forces 13 101 13 [1,6,11,10,0,2,0,4,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265487 : Forces 13 101 13 [1,6,11,10,12,2,0,4,9,0,5,3] [] Required := by
  refine priced 10003 [(303,p 0xc98a48c520992730939439c8),(758,p 0x64c52462904c939841ca),(454,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step265488 : Forces 13 101 13 [1,6,11,10,0,2,12,4,9,0,5,3] [] Required := by
  refine collision 1 4 5 9 27 ?_
  decide +kernel

theorem step265489 : Forces 13 101 13 [1,6,11,10,0,2,0,4,9,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step177591 : Forces 13 101 12 [1,6,11,10,0,2,0,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step265486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265487⟩, True.intro⟩, step265488⟩, True.intro⟩, True.intro⟩, step265489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177592 : Forces 13 101 12 [1,6,0,10,11,2,0,4,9,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step177593 : Forces 13 101 12 [1,6,0,10,0,2,11,4,9,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step177594 : Forces 13 101 12 [1,6,0,10,0,2,0,4,9,11,5,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110541 : Forces 13 101 11 [1,6,0,10,0,2,0,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step177590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177591⟩, True.intro⟩, step177592⟩, True.intro⟩, step177593⟩, True.intro⟩, True.intro⟩, step177594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177595 : Forces 13 101 12 [1,6,0,0,10,2,0,4,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step406991 : Forces 13 101 15 [1,6,11,0,10,2,0,4,9,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step406992 : Forces 13 101 15 [1,6,11,14,10,2,0,4,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step406993 : Forces 13 101 15 [1,6,11,0,10,2,14,4,9,0,5,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step406994 : Forces 13 101 15 [1,6,11,0,10,2,0,4,9,14,5,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step355287 : Forces 13 101 14 [1,6,11,0,10,2,0,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step406991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406992⟩, True.intro⟩, True.intro⟩, step406993⟩, True.intro⟩, True.intro⟩, step406994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265490 : Forces 13 101 13 [1,6,11,0,10,2,0,4,9,0,5,3] [] Required := by
  refine advance 7 9 ?_ step355287
  decide +kernel

theorem step177596 : Forces 13 101 12 [1,6,11,0,10,2,0,4,9,0,5,3] [] Required := by
  refine advance 4 6 ?_ step265490
  decide +kernel

theorem step177597 : Forces 13 101 12 [1,6,0,11,10,2,0,4,9,0,5,3] [] Required := by
  refine priced 9997 [(345,p 0xc98a48c520a94730939441c834618830c2),(86,p 0x64c52462904c939841ca34618830c2),(603,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step177598 : Forces 13 101 12 [1,6,0,0,10,2,11,4,9,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step177599 : Forces 13 101 12 [1,6,0,0,10,2,0,4,9,11,5,3] [] Required := by
  refine priced 10 [(1,p 0x1120e60e728d24418820c2),(1,p 0x1120e60e728d24318818c2)] ?_
  decide +kernel

theorem step110542 : Forces 13 101 11 [1,6,0,0,10,2,0,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step177595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177596⟩, step177597⟩, True.intro⟩, True.intro⟩, step177598⟩, True.intro⟩, True.intro⟩, step177599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110543 : Forces 13 101 11 [1,6,0,0,0,2,10,4,9,0,5,3] [] Required := by
  refine priced 9999 [(119,p 0x19314918a40c51c628c5533c718838c2),(1071,p 0x64c524529044d24418820c2),(596,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step110544 : Forces 13 101 11 [1,6,0,0,0,2,0,4,9,10,5,3] [] Required := by
  refine priced 9996 [(45,p 0x2e59cc4d13c618830c2),(128,p 0x2e59cc45134618830c2),(45,p 0x2a51cc44f34618830c2),(21,p 0x2241cc44f34418820c2),(12,p 0x2241cc44d24418820c2),(907,p 0x2241cc3cd24418820c2),(21,p 0x2241cc3cd24318818c2),(317,p 0x2241cc3cd1c318818c2),(66,p 0x2241cc3491c318818c2),(140,p 0x1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step58240 : Forces 13 101 10 [1,6,0,0,0,2,0,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step110539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110540⟩, step110541⟩, step110542⟩, True.intro⟩, step110543⟩, True.intro⟩, True.intro⟩, step110544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110545 : Forces 13 101 11 [1,6,0,0,0,2,0,4,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110546 : Forces 13 101 11 [1,6,10,0,0,2,0,4,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step177600 : Forces 13 101 12 [1,6,0,10,0,2,0,4,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177601 : Forces 13 101 12 [1,6,11,10,0,2,0,4,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step265491 : Forces 13 101 13 [1,6,0,10,11,2,0,4,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265492 : Forces 13 101 13 [1,6,12,10,11,2,0,4,0,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c8)] ?_
  decide +kernel

theorem step265493 : Forces 13 101 13 [1,6,0,10,11,2,12,4,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step265494 : Forces 13 101 13 [1,6,0,10,11,2,0,4,12,9,5,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step177602 : Forces 13 101 12 [1,6,0,10,11,2,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step265491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265493⟩, True.intro⟩, step265494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177603 : Forces 13 101 12 [1,6,0,10,0,2,11,4,0,9,5,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step177604 : Forces 13 101 12 [1,6,0,10,0,2,0,4,11,9,5,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110547 : Forces 13 101 11 [1,6,0,10,0,2,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step177600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177601⟩, True.intro⟩, step177602⟩, True.intro⟩, step177603⟩, True.intro⟩, step177604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177605 : Forces 13 101 12 [1,6,0,0,10,2,0,4,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177606 : Forces 13 101 12 [1,6,11,0,10,2,0,4,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step355288 : Forces 13 101 14 [1,6,0,11,10,2,0,4,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433427 : Forces 13 101 16 [1,6,13,11,10,2,0,4,0,9,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433428 : Forces 13 101 16 [1,6,13,11,10,2,15,4,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step433429 : Forces 13 101 16 [1,6,13,11,10,2,0,4,15,9,5,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step406995 : Forces 13 101 15 [1,6,13,11,10,2,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step433427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433428⟩, True.intro⟩, step433429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355289 : Forces 13 101 14 [1,6,13,11,10,2,0,4,0,9,5,3] [] Required := by
  refine advance 9 11 ?_ step406995
  decide +kernel

theorem step355290 : Forces 13 101 14 [1,6,0,11,10,2,13,4,0,9,5,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step355291 : Forces 13 101 14 [1,6,0,11,10,2,0,4,13,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step265495 : Forces 13 101 13 [1,6,0,11,10,2,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step355288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355290⟩, True.intro⟩, step355291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177607 : Forces 13 101 12 [1,6,0,11,10,2,0,4,0,9,5,3] [] Required := by
  refine advance 4 6 ?_ step265495
  decide +kernel

theorem step177608 : Forces 13 101 12 [1,6,0,0,10,2,11,4,0,9,5,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step177609 : Forces 13 101 12 [1,6,0,0,10,2,0,4,11,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x1120e60e728d24418820c2),(1,p 0x1120e60e728d24318818c2)] ?_
  decide +kernel

theorem step110548 : Forces 13 101 11 [1,6,0,0,10,2,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step177605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177606⟩, step177607⟩, True.intro⟩, True.intro⟩, step177608⟩, True.intro⟩, step177609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110549 : Forces 13 101 11 [1,6,0,0,0,2,10,4,0,9,5,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step110550 : Forces 13 101 11 [1,6,0,0,0,2,0,4,10,9,5,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step58241 : Forces 13 101 10 [1,6,0,0,0,2,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step110545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110546⟩, step110547⟩, step110548⟩, True.intro⟩, step110549⟩, True.intro⟩, step110550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26746 : Forces 13 101 9 [1,6,0,0,0,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step58235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58236⟩, step58237⟩, step58238⟩, True.intro⟩, step58239⟩, True.intro⟩, step58240⟩, step58241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12176 : Forces 13 101 8 [1,6,0,0,0,2,0,4,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step26746
  decide +kernel

theorem step5323 : Forces 13 101 7 [1,6,0,0,0,2,0,4,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step12176
  decide +kernel

theorem step12177 : Forces 13 101 8 [1,0,6,0,0,2,0,4,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step12178 : Forces 13 101 8 [1,7,6,0,0,2,0,4,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12179 : Forces 13 101 8 [1,0,6,7,0,2,0,4,0,0,5,3] [] Required := by
  refine priced 10003 [(667,p 0x32c98941324e622394818a3122082),(1000,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step12180 : Forces 13 101 8 [1,0,6,0,7,2,0,4,0,0,5,3] [] Required := by
  refine priced 9999 [(377,p 0x32c98941528e61272911c831a3082),(472,p 0x32c98941324e610728d1883122082),(189,p 0x32992941120e60e728b10830e1882),(1037,p 0x294a0a1082),(283,p 0xa1082)] ?_
  decide +kernel

theorem step12181 : Forces 13 101 8 [1,0,6,0,0,2,7,4,0,0,5,3] [] Required := by
  refine priced 10006 [(417,p 0x32c98940c49c624c4d120831e3882),(333,p 0x32a92940949c4a4c3c910830e1882),(167,p 0x194c94a04a4e34910830e1882),(583,p 0x324a522c910830e1882),(167,p 0x2a4a522c910830e1882)] ?_
  decide +kernel

theorem step12182 : Forces 13 101 8 [1,0,6,0,0,2,0,4,7,0,5,3] [] Required := by
  refine priced 9999 [(270,p 0x32629231482a49cc4d11c831a3082),(811,p 0x32629231482649cc44d1483122082),(270,p 0x10840a1082),(946,p 0xa1082)] ?_
  decide +kernel

theorem step12183 : Forces 13 101 8 [1,0,6,0,0,2,0,4,0,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x192d282241cc44d1883122082),(1,p 0x1525282241cc34910830e1882)] ?_
  decide +kernel

theorem step5324 : Forces 13 101 7 [1,0,6,0,0,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step12177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12178⟩, True.intro⟩, step12179⟩, step12180⟩, True.intro⟩, step12181⟩, True.intro⟩, step12182⟩, step12183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12184 : Forces 13 101 8 [1,0,0,6,0,2,0,4,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step12185 : Forces 13 101 8 [1,7,0,6,0,2,0,4,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12186 : Forces 13 101 8 [1,0,7,6,0,2,0,4,0,0,5,3] [] Required := by
  refine priced 10003 [(667,p 0x32c98941324e622394818a3122082),(1000,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step12187 : Forces 13 101 8 [1,0,0,6,7,2,0,4,0,0,5,3] [] Required := by
  refine priced 10001 [(250,p 0x32c98941324e610728839079a3082),(750,p 0x32c98941324e61072873905962882),(167,p 0x18a5111ce60a1082)] ?_
  decide +kernel

theorem step12188 : Forces 13 101 8 [1,0,0,6,0,2,7,4,0,0,5,3] [] Required := by
  refine priced 10001 [(333,p 0x32c98940a49c4a4c4482906962882),(334,p 0x32c98940a49c4a4c4482906922082),(666,p 0x195494a04a4e3462904922082),(667,p 0x294a0a1082)] ?_
  decide +kernel

theorem step12189 : Forces 13 101 8 [1,0,0,6,0,2,0,4,7,0,5,3] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4c829079a3082),(371,p 0x32629231482649cc3c62906922082),(370,p 0x32629229482649cc3462904922082),(926,p 0xa1082)] ?_
  decide +kernel

theorem step58242 : Forces 13 101 10 [1,0,0,6,0,2,0,4,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step177610 : Forces 13 101 12 [1,9,0,6,0,2,0,4,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177611 : Forces 13 101 12 [1,9,11,6,0,2,0,4,0,7,5,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step177612 : Forces 13 101 12 [1,9,0,6,11,2,0,4,0,7,5,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step177613 : Forces 13 101 12 [1,9,0,6,0,2,11,4,0,7,5,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step177614 : Forces 13 101 12 [1,9,0,6,0,2,0,4,11,7,5,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step110551 : Forces 13 101 11 [1,9,0,6,0,2,0,4,0,7,5,3] [] Required := by
  refine splitGap ?_ step177610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177611⟩, True.intro⟩, step177612⟩, True.intro⟩, step177613⟩, True.intro⟩, step177614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58243 : Forces 13 101 10 [1,9,0,6,0,2,0,4,0,7,5,3] [] Required := by
  refine advance 0 2 ?_ step110551
  decide +kernel

theorem step58244 : Forces 13 101 10 [1,0,9,6,0,2,0,4,0,7,5,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step58245 : Forces 13 101 10 [1,0,0,6,9,2,0,4,0,7,5,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step58246 : Forces 13 101 10 [1,0,0,6,0,2,9,4,0,7,5,3] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step58247 : Forces 13 101 10 [1,0,0,6,0,2,0,4,9,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step26747 : Forces 13 101 9 [1,0,0,6,0,2,0,4,0,7,5,3] [] Required := by
  refine splitGap ?_ step58242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58243⟩, step58244⟩, True.intro⟩, step58245⟩, True.intro⟩, step58246⟩, True.intro⟩, step58247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12190 : Forces 13 101 8 [1,0,0,6,0,2,0,4,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step26747
  decide +kernel

theorem step5325 : Forces 13 101 7 [1,0,0,6,0,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step12184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12185⟩, step12186⟩, True.intro⟩, step12187⟩, True.intro⟩, step12188⟩, True.intro⟩, step12189⟩, step12190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5326 : Forces 13 101 7 [1,0,0,0,6,2,0,4,0,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step5327 : Forces 13 101 7 [1,0,0,0,0,2,6,4,0,0,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5328 : Forces 13 101 7 [1,0,0,0,0,2,0,4,6,0,5,3] [] Required := by
  refine priced 80 [(1,p 0x64c524629064b3989a679a3082),(1,p 0x64c52462905ca3989a269a3082),(6,p 0x64c52462904c939889a6922082),(2,p 0x1238a1082),(5,p 0x38a1082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step12191 : Forces 13 101 8 [1,0,0,0,0,2,0,4,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step12192 : Forces 13 101 8 [1,7,0,0,0,2,0,4,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12193 : Forces 13 101 8 [1,0,7,0,0,2,0,4,0,6,5,3] [] Required := by
  refine priced 10 [(1,p 0x192d282241cc44d1883122082),(1,p 0x1525282241cc34910830e1882)] ?_
  decide +kernel

theorem step58248 : Forces 13 101 10 [1,0,0,7,0,2,0,4,0,6,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step265496 : Forces 13 101 13 [1,9,0,7,0,2,0,4,0,6,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step355292 : Forces 13 101 14 [1,9,12,7,0,2,0,4,0,6,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step355293 : Forces 13 101 14 [1,9,12,7,13,2,0,4,0,6,5,3] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step355294 : Forces 13 101 14 [1,9,12,7,0,2,13,4,0,6,5,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step355295 : Forces 13 101 14 [1,9,12,7,0,2,0,4,13,6,5,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step265497 : Forces 13 101 13 [1,9,12,7,0,2,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step355292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355293⟩, True.intro⟩, step355294⟩, True.intro⟩, step355295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265498 : Forces 13 101 13 [1,9,0,7,12,2,0,4,0,6,5,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step265499 : Forces 13 101 13 [1,9,0,7,0,2,12,4,0,6,5,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step265500 : Forces 13 101 13 [1,9,0,7,0,2,0,4,12,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177615 : Forces 13 101 12 [1,9,0,7,0,2,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step265496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265497⟩, True.intro⟩, step265498⟩, True.intro⟩, step265499⟩, True.intro⟩, step265500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110552 : Forces 13 101 11 [1,9,0,7,0,2,0,4,0,6,5,3] [] Required := by
  refine advance 9 11 ?_ step177615
  decide +kernel

theorem step58249 : Forces 13 101 10 [1,9,0,7,0,2,0,4,0,6,5,3] [] Required := by
  refine advance 0 2 ?_ step110552
  decide +kernel

theorem step58250 : Forces 13 101 10 [1,0,9,7,0,2,0,4,0,6,5,3] [] Required := by
  refine priced 10003 [(667,p 0xc98941324e622394818a3122082),(166,p 0x5ca4a0890730d18a4122082),(834,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step58251 : Forces 13 101 10 [1,0,0,7,9,2,0,4,0,6,5,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step58252 : Forces 13 101 10 [1,0,0,7,0,2,9,4,0,6,5,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step58253 : Forces 13 101 10 [1,0,0,7,0,2,0,4,9,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step26748 : Forces 13 101 9 [1,0,0,7,0,2,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step58248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58249⟩, step58250⟩, True.intro⟩, step58251⟩, True.intro⟩, step58252⟩, True.intro⟩, step58253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12194 : Forces 13 101 8 [1,0,0,7,0,2,0,4,0,6,5,3] [] Required := by
  refine advance 10 12 ?_ step26748
  decide +kernel

theorem step12195 : Forces 13 101 8 [1,0,0,0,7,2,0,4,0,6,5,3] [] Required := by
  refine priced 10002 [(1000,p 0x1931282241cc20e51a6922082),(667,p 0x1525282241cc20e51a38e1882),(666,p 0xa1082)] ?_
  decide +kernel

theorem step12196 : Forces 13 101 8 [1,0,0,0,0,2,7,4,0,6,5,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step12197 : Forces 13 101 8 [1,0,0,0,0,2,0,4,7,6,5,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step5329 : Forces 13 101 7 [1,0,0,0,0,2,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step12191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12192⟩, step12193⟩, step12194⟩, step12195⟩, True.intro⟩, step12196⟩, True.intro⟩, step12197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1987 : Forces 13 101 6 [1,0,0,0,0,2,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step5322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5323⟩, step5324⟩, step5325⟩, step5326⟩, True.intro⟩, step5327⟩, True.intro⟩, step5328⟩, step5329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1988 : Forces 13 101 6 [1,0,0,0,0,2,0,0,4,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939889e5962882),(1,p 0x32c98a4934c839879a4922082),(1,p 0xc98a51344739869638e1882)] ?_
  decide +kernel

end Pure13L101

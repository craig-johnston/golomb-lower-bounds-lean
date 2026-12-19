import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121664 : Forces 13 101 11 [1,6,9,0,0,0,0,4,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step194199 : Forces 13 101 12 [1,6,9,10,0,0,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step194200 : Forces 13 101 12 [1,6,9,10,11,0,0,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step365515 : Forces 13 101 14 [1,6,9,10,0,11,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412401 : Forces 13 101 15 [1,6,9,10,13,11,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412402 : Forces 13 101 15 [1,6,9,10,13,11,14,4,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step412403 : Forces 13 101 15 [1,6,9,10,13,11,0,4,8,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step365516 : Forces 13 101 14 [1,6,9,10,13,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412402⟩, True.intro⟩, True.intro⟩, step412403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365517 : Forces 13 101 14 [1,6,9,10,0,11,13,4,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step365518 : Forces 13 101 14 [1,6,9,10,0,11,0,4,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282964 : Forces 13 101 13 [1,6,9,10,0,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365516⟩, True.intro⟩, step365517⟩, True.intro⟩, True.intro⟩, step365518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194201 : Forces 13 101 12 [1,6,9,10,0,11,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282964
  decide +kernel

theorem step194202 : Forces 13 101 12 [1,6,9,10,0,0,11,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194203 : Forces 13 101 12 [1,6,9,10,0,0,0,4,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121665 : Forces 13 101 11 [1,6,9,10,0,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194200⟩, step194201⟩, step194202⟩, True.intro⟩, True.intro⟩, step194203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194204 : Forces 13 101 12 [1,6,9,0,10,0,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step365519 : Forces 13 101 14 [1,6,9,11,10,0,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step412404 : Forces 13 101 15 [1,6,9,11,10,13,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412405 : Forces 13 101 15 [1,6,9,11,10,13,14,4,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step412406 : Forces 13 101 15 [1,6,9,11,10,13,0,4,8,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365520 : Forces 13 101 14 [1,6,9,11,10,13,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412405⟩, True.intro⟩, True.intro⟩, step412406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412407 : Forces 13 101 15 [1,6,9,11,10,0,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412408 : Forces 13 101 15 [1,6,9,11,10,14,13,4,8,0,2,3] [] Required := by
  refine collision 0 4 5 7 27 ?_
  decide +kernel

theorem step412409 : Forces 13 101 15 [1,6,9,11,10,0,13,4,8,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365521 : Forces 13 101 14 [1,6,9,11,10,0,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365522 : Forces 13 101 14 [1,6,9,11,10,0,0,4,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282965 : Forces 13 101 13 [1,6,9,11,10,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365520⟩, step365521⟩, True.intro⟩, True.intro⟩, step365522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194205 : Forces 13 101 12 [1,6,9,11,10,0,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282965
  decide +kernel

theorem step365523 : Forces 13 101 14 [1,6,9,0,10,11,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412410 : Forces 13 101 15 [1,6,9,13,10,11,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412411 : Forces 13 101 15 [1,6,9,13,10,11,14,4,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step412412 : Forces 13 101 15 [1,6,9,13,10,11,0,4,8,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365524 : Forces 13 101 14 [1,6,9,13,10,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412411⟩, True.intro⟩, True.intro⟩, step412412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412413 : Forces 13 101 15 [1,6,9,0,10,11,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412414 : Forces 13 101 15 [1,6,9,14,10,11,13,4,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step412415 : Forces 13 101 15 [1,6,9,0,10,11,13,4,8,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365525 : Forces 13 101 14 [1,6,9,0,10,11,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365526 : Forces 13 101 14 [1,6,9,0,10,11,0,4,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282966 : Forces 13 101 13 [1,6,9,0,10,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365524⟩, True.intro⟩, True.intro⟩, step365525⟩, True.intro⟩, True.intro⟩, step365526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194206 : Forces 13 101 12 [1,6,9,0,10,11,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282966
  decide +kernel

theorem step194207 : Forces 13 101 12 [1,6,9,0,10,0,11,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194208 : Forces 13 101 12 [1,6,9,0,10,0,0,4,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121666 : Forces 13 101 11 [1,6,9,0,10,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194205⟩, True.intro⟩, step194206⟩, step194207⟩, True.intro⟩, True.intro⟩, step194208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194209 : Forces 13 101 12 [1,6,9,0,0,10,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step365527 : Forces 13 101 14 [1,6,9,11,0,10,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412416 : Forces 13 101 15 [1,6,9,11,13,10,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412417 : Forces 13 101 15 [1,6,9,11,13,10,14,4,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step412418 : Forces 13 101 15 [1,6,9,11,13,10,0,4,8,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365528 : Forces 13 101 14 [1,6,9,11,13,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412417⟩, True.intro⟩, True.intro⟩, step412418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365529 : Forces 13 101 14 [1,6,9,11,0,10,13,4,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step365530 : Forces 13 101 14 [1,6,9,11,0,10,0,4,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282967 : Forces 13 101 13 [1,6,9,11,0,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365528⟩, True.intro⟩, step365529⟩, True.intro⟩, True.intro⟩, step365530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194210 : Forces 13 101 12 [1,6,9,11,0,10,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282967
  decide +kernel

theorem step365531 : Forces 13 101 14 [1,6,9,0,11,10,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412419 : Forces 13 101 15 [1,6,9,13,11,10,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412420 : Forces 13 101 15 [1,6,9,13,11,10,14,4,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step412421 : Forces 13 101 15 [1,6,9,13,11,10,0,4,8,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365532 : Forces 13 101 14 [1,6,9,13,11,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412420⟩, True.intro⟩, True.intro⟩, step412421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412422 : Forces 13 101 15 [1,6,9,0,11,10,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412423 : Forces 13 101 15 [1,6,9,14,11,10,13,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step412424 : Forces 13 101 15 [1,6,9,0,11,10,13,4,8,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365533 : Forces 13 101 14 [1,6,9,0,11,10,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365534 : Forces 13 101 14 [1,6,9,0,11,10,0,4,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282968 : Forces 13 101 13 [1,6,9,0,11,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365532⟩, True.intro⟩, True.intro⟩, step365533⟩, True.intro⟩, True.intro⟩, step365534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194211 : Forces 13 101 12 [1,6,9,0,11,10,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282968
  decide +kernel

theorem step194212 : Forces 13 101 12 [1,6,9,0,0,10,11,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194213 : Forces 13 101 12 [1,6,9,0,0,10,0,4,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121667 : Forces 13 101 11 [1,6,9,0,0,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194210⟩, step194211⟩, True.intro⟩, step194212⟩, True.intro⟩, True.intro⟩, step194213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121668 : Forces 13 101 11 [1,6,9,0,0,0,10,4,8,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5286962108),(1,p 0x6962108)] ?_
  decide +kernel

theorem step121669 : Forces 13 101 11 [1,6,9,0,0,0,0,4,8,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66385 : Forces 13 101 10 [1,6,9,0,0,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step121664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121665⟩, step121666⟩, step121667⟩, step121668⟩, True.intro⟩, True.intro⟩, step121669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121670 : Forces 13 101 11 [1,6,0,9,0,0,0,4,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step194214 : Forces 13 101 12 [1,6,10,9,0,0,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step194215 : Forces 13 101 12 [1,6,10,9,11,0,0,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step365535 : Forces 13 101 14 [1,6,10,9,0,11,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412425 : Forces 13 101 15 [1,6,10,9,13,11,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412426 : Forces 13 101 15 [1,6,10,9,13,11,14,4,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step412427 : Forces 13 101 15 [1,6,10,9,13,11,0,4,8,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step365536 : Forces 13 101 14 [1,6,10,9,13,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412426⟩, True.intro⟩, True.intro⟩, step412427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365537 : Forces 13 101 14 [1,6,10,9,0,11,13,4,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step365538 : Forces 13 101 14 [1,6,10,9,0,11,0,4,8,13,2,3] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step282969 : Forces 13 101 13 [1,6,10,9,0,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365536⟩, True.intro⟩, step365537⟩, True.intro⟩, True.intro⟩, step365538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194216 : Forces 13 101 12 [1,6,10,9,0,11,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282969
  decide +kernel

theorem step365539 : Forces 13 101 14 [1,6,10,9,0,0,11,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step412428 : Forces 13 101 15 [1,6,10,9,13,0,11,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412429 : Forces 13 101 15 [1,6,10,9,13,14,11,4,8,0,2,3] [] Required := by
  refine collision 1 4 5 7 25 ?_
  decide +kernel

theorem step412430 : Forces 13 101 15 [1,6,10,9,13,0,11,4,8,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step365540 : Forces 13 101 14 [1,6,10,9,13,0,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412431 : Forces 13 101 15 [1,6,10,9,0,13,11,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412432 : Forces 13 101 15 [1,6,10,9,14,13,11,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step412433 : Forces 13 101 15 [1,6,10,9,0,13,11,4,8,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step365541 : Forces 13 101 14 [1,6,10,9,0,13,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365542 : Forces 13 101 14 [1,6,10,9,0,0,11,4,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282970 : Forces 13 101 13 [1,6,10,9,0,0,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365540⟩, step365541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194217 : Forces 13 101 12 [1,6,10,9,0,0,11,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282970
  decide +kernel

theorem step194218 : Forces 13 101 12 [1,6,10,9,0,0,0,4,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121671 : Forces 13 101 11 [1,6,10,9,0,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194215⟩, step194216⟩, step194217⟩, True.intro⟩, True.intro⟩, step194218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194219 : Forces 13 101 12 [1,6,0,9,10,0,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step365543 : Forces 13 101 14 [1,6,11,9,10,0,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step412434 : Forces 13 101 15 [1,6,11,9,10,13,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412435 : Forces 13 101 15 [1,6,11,9,10,13,14,4,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step412436 : Forces 13 101 15 [1,6,11,9,10,13,0,4,8,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365544 : Forces 13 101 14 [1,6,11,9,10,13,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412435⟩, True.intro⟩, True.intro⟩, step412436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365545 : Forces 13 101 14 [1,6,11,9,10,0,13,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365546 : Forces 13 101 14 [1,6,11,9,10,0,0,4,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282971 : Forces 13 101 13 [1,6,11,9,10,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365544⟩, step365545⟩, True.intro⟩, True.intro⟩, step365546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194220 : Forces 13 101 12 [1,6,11,9,10,0,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282971
  decide +kernel

theorem step365547 : Forces 13 101 14 [1,6,0,9,10,11,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step365548 : Forces 13 101 14 [1,6,13,9,10,11,0,4,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step412437 : Forces 13 101 15 [1,6,0,9,10,11,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412438 : Forces 13 101 15 [1,6,14,9,10,11,13,4,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step412439 : Forces 13 101 15 [1,6,0,9,10,11,13,4,8,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365549 : Forces 13 101 14 [1,6,0,9,10,11,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365550 : Forces 13 101 14 [1,6,0,9,10,11,0,4,8,13,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step282972 : Forces 13 101 13 [1,6,0,9,10,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365549⟩, True.intro⟩, True.intro⟩, step365550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194221 : Forces 13 101 12 [1,6,0,9,10,11,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282972
  decide +kernel

theorem step365551 : Forces 13 101 14 [1,6,0,9,10,0,11,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365552 : Forces 13 101 14 [1,6,13,9,10,0,11,4,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step365553 : Forces 13 101 14 [1,6,0,9,10,13,11,4,8,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step365554 : Forces 13 101 14 [1,6,0,9,10,0,11,4,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282973 : Forces 13 101 13 [1,6,0,9,10,0,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365552⟩, True.intro⟩, True.intro⟩, step365553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194222 : Forces 13 101 12 [1,6,0,9,10,0,11,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282973
  decide +kernel

theorem step194223 : Forces 13 101 12 [1,6,0,9,10,0,0,4,8,11,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step121672 : Forces 13 101 11 [1,6,0,9,10,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194220⟩, True.intro⟩, True.intro⟩, step194221⟩, step194222⟩, True.intro⟩, True.intro⟩, step194223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194224 : Forces 13 101 12 [1,6,0,9,0,10,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365555 : Forces 13 101 14 [1,6,11,9,0,10,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412440 : Forces 13 101 15 [1,6,11,9,13,10,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412441 : Forces 13 101 15 [1,6,11,9,13,10,14,4,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step412442 : Forces 13 101 15 [1,6,11,9,13,10,0,4,8,14,2,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step365556 : Forces 13 101 14 [1,6,11,9,13,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412441⟩, True.intro⟩, True.intro⟩, step412442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365557 : Forces 13 101 14 [1,6,11,9,0,10,13,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365558 : Forces 13 101 14 [1,6,11,9,0,10,0,4,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282974 : Forces 13 101 13 [1,6,11,9,0,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365556⟩, True.intro⟩, step365557⟩, True.intro⟩, True.intro⟩, step365558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194225 : Forces 13 101 12 [1,6,11,9,0,10,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282974
  decide +kernel

theorem step365559 : Forces 13 101 14 [1,6,0,9,11,10,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step365560 : Forces 13 101 14 [1,6,13,9,11,10,0,4,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step412443 : Forces 13 101 15 [1,6,0,9,11,10,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412444 : Forces 13 101 15 [1,6,14,9,11,10,13,4,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step412445 : Forces 13 101 15 [1,6,0,9,11,10,13,4,8,14,2,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step365561 : Forces 13 101 14 [1,6,0,9,11,10,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365562 : Forces 13 101 14 [1,6,0,9,11,10,0,4,8,13,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step282975 : Forces 13 101 13 [1,6,0,9,11,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365561⟩, True.intro⟩, True.intro⟩, step365562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194226 : Forces 13 101 12 [1,6,0,9,11,10,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282975
  decide +kernel

theorem step365563 : Forces 13 101 14 [1,6,0,9,0,10,11,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step412446 : Forces 13 101 15 [1,6,13,9,0,10,11,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412447 : Forces 13 101 15 [1,6,13,9,14,10,11,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step412448 : Forces 13 101 15 [1,6,13,9,0,10,11,4,8,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step365564 : Forces 13 101 14 [1,6,13,9,0,10,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365565 : Forces 13 101 14 [1,6,0,9,13,10,11,4,8,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step365566 : Forces 13 101 14 [1,6,0,9,0,10,11,4,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282976 : Forces 13 101 13 [1,6,0,9,0,10,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365564⟩, True.intro⟩, step365565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194227 : Forces 13 101 12 [1,6,0,9,0,10,11,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282976
  decide +kernel

theorem step194228 : Forces 13 101 12 [1,6,0,9,0,10,0,4,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step121673 : Forces 13 101 11 [1,6,0,9,0,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194225⟩, True.intro⟩, step194226⟩, True.intro⟩, step194227⟩, True.intro⟩, True.intro⟩, step194228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194229 : Forces 13 101 12 [1,6,0,9,0,0,10,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step365567 : Forces 13 101 14 [1,6,11,9,0,0,10,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step365568 : Forces 13 101 14 [1,6,11,9,13,0,10,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365569 : Forces 13 101 14 [1,6,11,9,0,13,10,4,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step365570 : Forces 13 101 14 [1,6,11,9,0,0,10,4,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282977 : Forces 13 101 13 [1,6,11,9,0,0,10,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365568⟩, step365569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194230 : Forces 13 101 12 [1,6,11,9,0,0,10,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282977
  decide +kernel

theorem step365571 : Forces 13 101 14 [1,6,0,9,11,0,10,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365572 : Forces 13 101 14 [1,6,13,9,11,0,10,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step435948 : Forces 13 101 16 [1,6,0,9,11,13,10,4,8,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435949 : Forces 13 101 16 [1,6,15,9,11,13,10,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step435950 : Forces 13 101 16 [1,6,0,9,11,13,10,4,8,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step412449 : Forces 13 101 15 [1,6,0,9,11,13,10,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step435948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365573 : Forces 13 101 14 [1,6,0,9,11,13,10,4,8,0,2,3] [] Required := by
  refine advance 6 8 ?_ step412449
  decide +kernel

theorem step365574 : Forces 13 101 14 [1,6,0,9,11,0,10,4,8,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step282978 : Forces 13 101 13 [1,6,0,9,11,0,10,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365572⟩, True.intro⟩, True.intro⟩, step365573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194231 : Forces 13 101 12 [1,6,0,9,11,0,10,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282978
  decide +kernel

theorem step365575 : Forces 13 101 14 [1,6,0,9,0,11,10,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365576 : Forces 13 101 14 [1,6,13,9,0,11,10,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step365577 : Forces 13 101 14 [1,6,0,9,13,11,10,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365578 : Forces 13 101 14 [1,6,0,9,0,11,10,4,8,13,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step282979 : Forces 13 101 13 [1,6,0,9,0,11,10,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365576⟩, True.intro⟩, step365577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194232 : Forces 13 101 12 [1,6,0,9,0,11,10,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282979
  decide +kernel

theorem step194233 : Forces 13 101 12 [1,6,0,9,0,0,10,4,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step121674 : Forces 13 101 11 [1,6,0,9,0,0,10,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194230⟩, True.intro⟩, step194231⟩, step194232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121675 : Forces 13 101 11 [1,6,0,9,0,0,0,4,8,10,2,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step66386 : Forces 13 101 10 [1,6,0,9,0,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step121670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121671⟩, True.intro⟩, step121672⟩, step121673⟩, step121674⟩, True.intro⟩, True.intro⟩, step121675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121676 : Forces 13 101 11 [1,6,0,0,9,0,0,4,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step194234 : Forces 13 101 12 [1,6,10,0,9,0,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step365579 : Forces 13 101 14 [1,6,10,11,9,0,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step412450 : Forces 13 101 15 [1,6,10,11,9,13,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412451 : Forces 13 101 15 [1,6,10,11,9,13,14,4,8,0,2,3] [] Required := by
  refine collision 1 4 5 7 27 ?_
  decide +kernel

theorem step412452 : Forces 13 101 15 [1,6,10,11,9,13,0,4,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365580 : Forces 13 101 14 [1,6,10,11,9,13,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412451⟩, True.intro⟩, True.intro⟩, step412452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365581 : Forces 13 101 14 [1,6,10,11,9,0,13,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step365582 : Forces 13 101 14 [1,6,10,11,9,0,0,4,8,13,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step282980 : Forces 13 101 13 [1,6,10,11,9,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365580⟩, step365581⟩, True.intro⟩, True.intro⟩, step365582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194235 : Forces 13 101 12 [1,6,10,11,9,0,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282980
  decide +kernel

theorem step365583 : Forces 13 101 14 [1,6,10,0,9,11,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412453 : Forces 13 101 15 [1,6,10,13,9,11,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412454 : Forces 13 101 15 [1,6,10,13,9,11,14,4,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step412455 : Forces 13 101 15 [1,6,10,13,9,11,0,4,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365584 : Forces 13 101 14 [1,6,10,13,9,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412454⟩, True.intro⟩, True.intro⟩, step412455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365585 : Forces 13 101 14 [1,6,10,0,9,11,13,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step365586 : Forces 13 101 14 [1,6,10,0,9,11,0,4,8,13,2,3] [] Required := by
  refine priced 6 [(1,p 0x990730739468841842082102)] ?_
  decide +kernel

theorem step282981 : Forces 13 101 13 [1,6,10,0,9,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365584⟩, True.intro⟩, True.intro⟩, step365585⟩, True.intro⟩, True.intro⟩, step365586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194236 : Forces 13 101 12 [1,6,10,0,9,11,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282981
  decide +kernel

theorem step365587 : Forces 13 101 14 [1,6,10,0,9,0,11,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step365588 : Forces 13 101 14 [1,6,10,13,9,0,11,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step412456 : Forces 13 101 15 [1,6,10,0,9,13,11,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412457 : Forces 13 101 15 [1,6,10,14,9,13,11,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step412458 : Forces 13 101 15 [1,6,10,0,9,13,11,4,8,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365589 : Forces 13 101 14 [1,6,10,0,9,13,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365590 : Forces 13 101 14 [1,6,10,0,9,0,11,4,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282982 : Forces 13 101 13 [1,6,10,0,9,0,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365588⟩, True.intro⟩, step365589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194237 : Forces 13 101 12 [1,6,10,0,9,0,11,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282982
  decide +kernel

theorem step194238 : Forces 13 101 12 [1,6,10,0,9,0,0,4,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121677 : Forces 13 101 11 [1,6,10,0,9,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194235⟩, True.intro⟩, step194236⟩, step194237⟩, True.intro⟩, True.intro⟩, step194238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194239 : Forces 13 101 12 [1,6,0,10,9,0,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step365591 : Forces 13 101 14 [1,6,11,10,9,0,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step412459 : Forces 13 101 15 [1,6,11,10,9,13,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412460 : Forces 13 101 15 [1,6,11,10,9,13,14,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412461 : Forces 13 101 15 [1,6,11,10,9,13,0,4,8,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365592 : Forces 13 101 14 [1,6,11,10,9,13,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412460⟩, True.intro⟩, True.intro⟩, step412461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365593 : Forces 13 101 14 [1,6,11,10,9,0,13,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365594 : Forces 13 101 14 [1,6,11,10,9,0,0,4,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282983 : Forces 13 101 13 [1,6,11,10,9,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365592⟩, step365593⟩, True.intro⟩, True.intro⟩, step365594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194240 : Forces 13 101 12 [1,6,11,10,9,0,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282983
  decide +kernel

theorem step365595 : Forces 13 101 14 [1,6,0,10,9,11,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step365596 : Forces 13 101 14 [1,6,13,10,9,11,0,4,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step412462 : Forces 13 101 15 [1,6,0,10,9,11,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412463 : Forces 13 101 15 [1,6,14,10,9,11,13,4,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step412464 : Forces 13 101 15 [1,6,0,10,9,11,13,4,8,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365597 : Forces 13 101 14 [1,6,0,10,9,11,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365598 : Forces 13 101 14 [1,6,0,10,9,11,0,4,8,13,2,3] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step282984 : Forces 13 101 13 [1,6,0,10,9,11,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365597⟩, True.intro⟩, True.intro⟩, step365598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194241 : Forces 13 101 12 [1,6,0,10,9,11,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282984
  decide +kernel

theorem step365599 : Forces 13 101 14 [1,6,0,10,9,0,11,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365600 : Forces 13 101 14 [1,6,13,10,9,0,11,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step412465 : Forces 13 101 15 [1,6,0,10,9,13,11,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412466 : Forces 13 101 15 [1,6,14,10,9,13,11,4,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step412467 : Forces 13 101 15 [1,6,0,10,9,13,11,4,8,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365601 : Forces 13 101 14 [1,6,0,10,9,13,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365602 : Forces 13 101 14 [1,6,0,10,9,0,11,4,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282985 : Forces 13 101 13 [1,6,0,10,9,0,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365600⟩, True.intro⟩, True.intro⟩, step365601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194242 : Forces 13 101 12 [1,6,0,10,9,0,11,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282985
  decide +kernel

theorem step194243 : Forces 13 101 12 [1,6,0,10,9,0,0,4,8,11,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step121678 : Forces 13 101 11 [1,6,0,10,9,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194240⟩, True.intro⟩, True.intro⟩, step194241⟩, step194242⟩, True.intro⟩, True.intro⟩, step194243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194244 : Forces 13 101 12 [1,6,0,0,9,10,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step365603 : Forces 13 101 14 [1,6,11,0,9,10,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412468 : Forces 13 101 15 [1,6,11,13,9,10,0,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412469 : Forces 13 101 15 [1,6,11,13,9,10,14,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412470 : Forces 13 101 15 [1,6,11,13,9,10,0,4,8,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365604 : Forces 13 101 14 [1,6,11,13,9,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412469⟩, True.intro⟩, True.intro⟩, step412470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365605 : Forces 13 101 14 [1,6,11,0,9,10,13,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365606 : Forces 13 101 14 [1,6,11,0,9,10,0,4,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282986 : Forces 13 101 13 [1,6,11,0,9,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365604⟩, True.intro⟩, True.intro⟩, step365605⟩, True.intro⟩, True.intro⟩, step365606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194245 : Forces 13 101 12 [1,6,11,0,9,10,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282986
  decide +kernel

theorem step365607 : Forces 13 101 14 [1,6,0,11,9,10,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step365608 : Forces 13 101 14 [1,6,13,11,9,10,0,4,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step412471 : Forces 13 101 15 [1,6,0,11,9,10,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412472 : Forces 13 101 15 [1,6,14,11,9,10,13,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412473 : Forces 13 101 15 [1,6,0,11,9,10,13,4,8,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365609 : Forces 13 101 14 [1,6,0,11,9,10,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365610 : Forces 13 101 14 [1,6,0,11,9,10,0,4,8,13,2,3] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step282987 : Forces 13 101 13 [1,6,0,11,9,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365609⟩, True.intro⟩, True.intro⟩, step365610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194246 : Forces 13 101 12 [1,6,0,11,9,10,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282987
  decide +kernel

theorem step365611 : Forces 13 101 14 [1,6,0,0,9,10,11,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step365612 : Forces 13 101 14 [1,6,13,0,9,10,11,4,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step412474 : Forces 13 101 15 [1,6,0,13,9,10,11,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412475 : Forces 13 101 15 [1,6,14,13,9,10,11,4,8,0,2,3] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step412476 : Forces 13 101 15 [1,6,0,13,9,10,11,4,8,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365613 : Forces 13 101 14 [1,6,0,13,9,10,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365614 : Forces 13 101 14 [1,6,0,0,9,10,11,4,8,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282988 : Forces 13 101 13 [1,6,0,0,9,10,11,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365612⟩, step365613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194247 : Forces 13 101 12 [1,6,0,0,9,10,11,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282988
  decide +kernel

theorem step194248 : Forces 13 101 12 [1,6,0,0,9,10,0,4,8,11,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step121679 : Forces 13 101 11 [1,6,0,0,9,10,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194245⟩, step194246⟩, True.intro⟩, True.intro⟩, step194247⟩, True.intro⟩, True.intro⟩, step194248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194249 : Forces 13 101 12 [1,6,0,0,9,0,10,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step365615 : Forces 13 101 14 [1,6,11,0,9,0,10,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step365616 : Forces 13 101 14 [1,6,11,13,9,0,10,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365617 : Forces 13 101 14 [1,6,11,0,9,13,10,4,8,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step365618 : Forces 13 101 14 [1,6,11,0,9,0,10,4,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282989 : Forces 13 101 13 [1,6,11,0,9,0,10,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365616⟩, True.intro⟩, step365617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194250 : Forces 13 101 12 [1,6,11,0,9,0,10,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282989
  decide +kernel

theorem step194251 : Forces 13 101 12 [1,6,0,11,9,0,10,4,8,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520628e4c931439882c518828c2),(435,p 0xc98a48c5205a8e4c831431882c518828c2),(2173,p 0x631818c6)] ?_
  decide +kernel

theorem step365619 : Forces 13 101 14 [1,6,0,0,9,11,10,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step365620 : Forces 13 101 14 [1,6,13,0,9,11,10,4,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step365621 : Forces 13 101 14 [1,6,0,13,9,11,10,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365622 : Forces 13 101 14 [1,6,0,0,9,11,10,4,8,13,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step282990 : Forces 13 101 13 [1,6,0,0,9,11,10,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365620⟩, step365621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194252 : Forces 13 101 12 [1,6,0,0,9,11,10,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step282990
  decide +kernel

theorem step194253 : Forces 13 101 12 [1,6,0,0,9,0,10,4,8,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step121680 : Forces 13 101 11 [1,6,0,0,9,0,10,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194250⟩, step194251⟩, True.intro⟩, step194252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121681 : Forces 13 101 11 [1,6,0,0,9,0,0,4,8,10,2,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step66387 : Forces 13 101 10 [1,6,0,0,9,0,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step121676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121677⟩, step121678⟩, True.intro⟩, step121679⟩, step121680⟩, True.intro⟩, True.intro⟩, step121681⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

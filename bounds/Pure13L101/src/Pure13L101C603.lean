import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63643 : Forces 13 101 10 [1,7,0,0,0,3,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step117480 : Forces 13 101 11 [1,7,9,0,0,3,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step187317 : Forces 13 101 12 [1,7,9,10,0,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step187318 : Forces 13 101 12 [1,7,9,10,11,3,0,5,0,0,2,4] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step187319 : Forces 13 101 12 [1,7,9,10,0,3,11,5,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step187320 : Forces 13 101 12 [1,7,9,10,0,3,0,5,11,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187321 : Forces 13 101 12 [1,7,9,10,0,3,0,5,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117481 : Forces 13 101 11 [1,7,9,10,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187318⟩, True.intro⟩, step187319⟩, True.intro⟩, step187320⟩, step187321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187322 : Forces 13 101 12 [1,7,9,0,10,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187323 : Forces 13 101 12 [1,7,9,11,10,3,0,5,0,0,2,4] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step187324 : Forces 13 101 12 [1,7,9,0,10,3,11,5,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step187325 : Forces 13 101 12 [1,7,9,0,10,3,0,5,11,0,2,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step187326 : Forces 13 101 12 [1,7,9,0,10,3,0,5,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117482 : Forces 13 101 11 [1,7,9,0,10,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187323⟩, True.intro⟩, True.intro⟩, step187324⟩, True.intro⟩, step187325⟩, step187326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117483 : Forces 13 101 11 [1,7,9,0,0,3,10,5,0,0,2,4] [] Required := by
  refine priced 5 [(1,p 0x32992940d2c420c2104),(1,p 0x5d325281a2108)] ?_
  decide +kernel

theorem step187327 : Forces 13 101 12 [1,7,9,0,0,3,0,5,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step275452 : Forces 13 101 13 [1,7,9,11,0,3,0,5,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275453 : Forces 13 101 13 [1,7,9,11,12,3,0,5,10,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step275454 : Forces 13 101 13 [1,7,9,11,0,3,12,5,10,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step275455 : Forces 13 101 13 [1,7,9,11,0,3,0,5,10,12,2,4] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step187328 : Forces 13 101 12 [1,7,9,11,0,3,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step275452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275453⟩, True.intro⟩, step275454⟩, True.intro⟩, True.intro⟩, step275455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275456 : Forces 13 101 13 [1,7,9,0,11,3,0,5,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step275457 : Forces 13 101 13 [1,7,9,12,11,3,0,5,10,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step275458 : Forces 13 101 13 [1,7,9,0,11,3,12,5,10,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step275459 : Forces 13 101 13 [1,7,9,0,11,3,0,5,10,12,2,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step187329 : Forces 13 101 12 [1,7,9,0,11,3,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step275456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275457⟩, True.intro⟩, True.intro⟩, step275458⟩, True.intro⟩, True.intro⟩, step275459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187330 : Forces 13 101 12 [1,7,9,0,0,3,11,5,10,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step187331 : Forces 13 101 12 [1,7,9,0,0,3,0,5,10,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117484 : Forces 13 101 11 [1,7,9,0,0,3,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step187327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187328⟩, step187329⟩, True.intro⟩, step187330⟩, True.intro⟩, True.intro⟩, step187331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117485 : Forces 13 101 11 [1,7,9,0,0,3,0,5,0,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step63644 : Forces 13 101 10 [1,7,9,0,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117481⟩, step117482⟩, True.intro⟩, step117483⟩, True.intro⟩, step117484⟩, step117485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117486 : Forces 13 101 11 [1,7,0,9,0,3,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187332 : Forces 13 101 12 [1,7,10,9,0,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step187333 : Forces 13 101 12 [1,7,10,9,11,3,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step187334 : Forces 13 101 12 [1,7,10,9,0,3,11,5,0,0,2,4] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step275460 : Forces 13 101 13 [1,7,10,9,0,3,0,5,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275461 : Forces 13 101 13 [1,7,10,9,12,3,0,5,11,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c5245a904c839841ca)] ?_
  decide +kernel

theorem step275462 : Forces 13 101 13 [1,7,10,9,0,3,12,5,11,0,2,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step275463 : Forces 13 101 13 [1,7,10,9,0,3,0,5,11,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187335 : Forces 13 101 12 [1,7,10,9,0,3,0,5,11,0,2,4] [] Required := by
  refine splitGap ?_ step275460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275461⟩, True.intro⟩, step275462⟩, True.intro⟩, True.intro⟩, step275463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187336 : Forces 13 101 12 [1,7,10,9,0,3,0,5,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117487 : Forces 13 101 11 [1,7,10,9,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187333⟩, True.intro⟩, step187334⟩, True.intro⟩, step187335⟩, step187336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187337 : Forces 13 101 12 [1,7,0,9,10,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step187338 : Forces 13 101 12 [1,7,11,9,10,3,0,5,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step187339 : Forces 13 101 12 [1,7,0,9,10,3,11,5,0,0,2,4] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step187340 : Forces 13 101 12 [1,7,0,9,10,3,0,5,11,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187341 : Forces 13 101 12 [1,7,0,9,10,3,0,5,0,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117488 : Forces 13 101 11 [1,7,0,9,10,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187339⟩, True.intro⟩, step187340⟩, step187341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187342 : Forces 13 101 12 [1,7,0,9,0,3,10,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187343 : Forces 13 101 12 [1,7,11,9,0,3,10,5,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step187344 : Forces 13 101 12 [1,7,0,9,11,3,10,5,0,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0xcb26250312718930b4944a4844818838c2),(1153,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step275464 : Forces 13 101 13 [1,7,0,9,0,3,10,5,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275465 : Forces 13 101 13 [1,7,12,9,0,3,10,5,11,0,2,4] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step275466 : Forces 13 101 13 [1,7,0,9,12,3,10,5,11,0,2,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step275467 : Forces 13 101 13 [1,7,0,9,0,3,10,5,11,12,2,4] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step187345 : Forces 13 101 12 [1,7,0,9,0,3,10,5,11,0,2,4] [] Required := by
  refine splitGap ?_ step275464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275465⟩, True.intro⟩, step275466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187346 : Forces 13 101 12 [1,7,0,9,0,3,10,5,0,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117489 : Forces 13 101 11 [1,7,0,9,0,3,10,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187343⟩, True.intro⟩, step187344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187345⟩, step187346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187347 : Forces 13 101 12 [1,7,0,9,0,3,0,5,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275468 : Forces 13 101 13 [1,7,11,9,0,3,0,5,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275469 : Forces 13 101 13 [1,7,11,9,12,3,0,5,10,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step275470 : Forces 13 101 13 [1,7,11,9,0,3,12,5,10,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step275471 : Forces 13 101 13 [1,7,11,9,0,3,0,5,10,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187348 : Forces 13 101 12 [1,7,11,9,0,3,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step275468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275469⟩, True.intro⟩, step275470⟩, True.intro⟩, True.intro⟩, step275471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187349 : Forces 13 101 12 [1,7,0,9,11,3,0,5,10,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step275472 : Forces 13 101 13 [1,7,0,9,0,3,11,5,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275473 : Forces 13 101 13 [1,7,12,9,0,3,11,5,10,0,2,4] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step275474 : Forces 13 101 13 [1,7,0,9,12,3,11,5,10,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step275475 : Forces 13 101 13 [1,7,0,9,0,3,11,5,10,12,2,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step187350 : Forces 13 101 12 [1,7,0,9,0,3,11,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step275472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275473⟩, True.intro⟩, step275474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187351 : Forces 13 101 12 [1,7,0,9,0,3,0,5,10,11,2,4] [] Required := by
  refine priced 9998 [(769,p 0x1324e61e39482c418820c2),(769,p 0x1120e61e314824418820c2),(770,p 0x294a)] ?_
  decide +kernel

theorem step117490 : Forces 13 101 11 [1,7,0,9,0,3,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step187347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187348⟩, True.intro⟩, step187349⟩, True.intro⟩, step187350⟩, True.intro⟩, True.intro⟩, step187351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187352 : Forces 13 101 12 [1,7,0,9,0,3,0,5,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step361213 : Forces 13 101 14 [1,7,11,9,0,3,0,5,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step361214 : Forces 13 101 14 [1,7,11,9,13,3,0,5,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step361215 : Forces 13 101 14 [1,7,11,9,0,3,13,5,0,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step361216 : Forces 13 101 14 [1,7,11,9,0,3,0,5,13,10,2,4] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step275476 : Forces 13 101 13 [1,7,11,9,0,3,0,5,0,10,2,4] [] Required := by
  refine splitGap ?_ step361213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361214⟩, True.intro⟩, step361215⟩, True.intro⟩, step361216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187353 : Forces 13 101 12 [1,7,11,9,0,3,0,5,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275476
  decide +kernel

theorem step361217 : Forces 13 101 14 [1,7,0,9,11,3,0,5,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step361218 : Forces 13 101 14 [1,7,13,9,11,3,0,5,0,10,2,4] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step361219 : Forces 13 101 14 [1,7,0,9,11,3,13,5,0,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step361220 : Forces 13 101 14 [1,7,0,9,11,3,0,5,13,10,2,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step275477 : Forces 13 101 13 [1,7,0,9,11,3,0,5,0,10,2,4] [] Required := by
  refine splitGap ?_ step361217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361219⟩, True.intro⟩, step361220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187354 : Forces 13 101 12 [1,7,0,9,11,3,0,5,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275477
  decide +kernel

theorem step187355 : Forces 13 101 12 [1,7,0,9,0,3,11,5,0,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step187356 : Forces 13 101 12 [1,7,0,9,0,3,0,5,11,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step117491 : Forces 13 101 11 [1,7,0,9,0,3,0,5,0,10,2,4] [] Required := by
  refine splitGap ?_ step187352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187353⟩, True.intro⟩, step187354⟩, True.intro⟩, step187355⟩, True.intro⟩, step187356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63645 : Forces 13 101 10 [1,7,0,9,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117487⟩, True.intro⟩, step117488⟩, True.intro⟩, step117489⟩, True.intro⟩, step117490⟩, step117491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117492 : Forces 13 101 11 [1,7,0,0,9,3,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step187357 : Forces 13 101 12 [1,7,10,0,9,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step187358 : Forces 13 101 12 [1,7,10,11,9,3,0,5,0,0,2,4] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step187359 : Forces 13 101 12 [1,7,10,0,9,3,11,5,0,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0xcb26250312718930b49499041882083902),(1153,p 0x194c94a02908)] ?_
  decide +kernel

theorem step361221 : Forces 13 101 14 [1,7,10,0,9,3,0,5,11,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361222 : Forces 13 101 14 [1,7,10,13,9,3,0,5,11,0,2,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step361223 : Forces 13 101 14 [1,7,10,0,9,3,13,5,11,0,2,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step361224 : Forces 13 101 14 [1,7,10,0,9,3,0,5,11,13,2,4] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step275478 : Forces 13 101 13 [1,7,10,0,9,3,0,5,11,0,2,4] [] Required := by
  refine splitGap ?_ step361221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361222⟩, True.intro⟩, True.intro⟩, step361223⟩, True.intro⟩, True.intro⟩, step361224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187360 : Forces 13 101 12 [1,7,10,0,9,3,0,5,11,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275478
  decide +kernel

theorem step187361 : Forces 13 101 12 [1,7,10,0,9,3,0,5,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117493 : Forces 13 101 11 [1,7,10,0,9,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187358⟩, True.intro⟩, True.intro⟩, step187359⟩, True.intro⟩, step187360⟩, step187361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187362 : Forces 13 101 12 [1,7,0,10,9,3,0,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step187363 : Forces 13 101 12 [1,7,11,10,9,3,0,5,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step187364 : Forces 13 101 12 [1,7,0,10,9,3,11,5,0,0,2,4] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step187365 : Forces 13 101 12 [1,7,0,10,9,3,0,5,11,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step410019 : Forces 13 101 15 [1,7,0,10,9,3,0,5,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step410020 : Forces 13 101 15 [1,7,14,10,9,3,0,5,0,11,2,4] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step410021 : Forces 13 101 15 [1,7,0,10,9,3,14,5,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step410022 : Forces 13 101 15 [1,7,0,10,9,3,0,5,14,11,2,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step361225 : Forces 13 101 14 [1,7,0,10,9,3,0,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step410019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410021⟩, True.intro⟩, step410022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275479 : Forces 13 101 13 [1,7,0,10,9,3,0,5,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361225
  decide +kernel

theorem step187366 : Forces 13 101 12 [1,7,0,10,9,3,0,5,0,11,2,4] [] Required := by
  refine advance 4 6 ?_ step275479
  decide +kernel

theorem step117494 : Forces 13 101 11 [1,7,0,10,9,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187364⟩, True.intro⟩, step187365⟩, step187366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117495 : Forces 13 101 11 [1,7,0,0,9,3,10,5,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187367 : Forces 13 101 12 [1,7,0,0,9,3,0,5,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step361226 : Forces 13 101 14 [1,7,11,0,9,3,0,5,10,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step361227 : Forces 13 101 14 [1,7,11,13,9,3,0,5,10,0,2,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step361228 : Forces 13 101 14 [1,7,11,0,9,3,13,5,10,0,2,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step361229 : Forces 13 101 14 [1,7,11,0,9,3,0,5,10,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step275480 : Forces 13 101 13 [1,7,11,0,9,3,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step361226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361227⟩, True.intro⟩, True.intro⟩, step361228⟩, True.intro⟩, True.intro⟩, step361229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187368 : Forces 13 101 12 [1,7,11,0,9,3,0,5,10,0,2,4] [] Required := by
  refine advance 4 6 ?_ step275480
  decide +kernel

theorem step187369 : Forces 13 101 12 [1,7,0,11,9,3,0,5,10,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187370 : Forces 13 101 12 [1,7,0,0,9,3,11,5,10,0,2,4] [] Required := by
  refine priced 9997 [(370,p 0x64c52462902d4716a3113c618830c2),(741,p 0x19314914a40d24418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step187371 : Forces 13 101 12 [1,7,0,0,9,3,0,5,10,11,2,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step117496 : Forces 13 101 11 [1,7,0,0,9,3,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step187367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187368⟩, step187369⟩, True.intro⟩, True.intro⟩, step187370⟩, True.intro⟩, True.intro⟩, step187371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117497 : Forces 13 101 11 [1,7,0,0,9,3,0,5,0,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63646 : Forces 13 101 10 [1,7,0,0,9,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117493⟩, step117494⟩, True.intro⟩, True.intro⟩, step117495⟩, True.intro⟩, step117496⟩, step117497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117498 : Forces 13 101 11 [1,7,0,0,0,3,9,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step117499 : Forces 13 101 11 [1,7,10,0,0,3,9,5,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step187372 : Forces 13 101 12 [1,7,0,10,0,3,9,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187373 : Forces 13 101 12 [1,7,11,10,0,3,9,5,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x174c94a0314a)] ?_
  decide +kernel

theorem step187374 : Forces 13 101 12 [1,7,0,10,11,3,9,5,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step187375 : Forces 13 101 12 [1,7,0,10,0,3,9,5,11,0,2,4] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step187376 : Forces 13 101 12 [1,7,0,10,0,3,9,5,0,11,2,4] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step117500 : Forces 13 101 11 [1,7,0,10,0,3,9,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step187372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187373⟩, True.intro⟩, step187374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187375⟩, step187376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117501 : Forces 13 101 11 [1,7,0,0,10,3,9,5,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117502 : Forces 13 101 11 [1,7,0,0,0,3,9,5,10,0,2,4] [] Required := by
  refine priced 9999 [(513,p 0x64c5245a9044f24418820c2),(256,p 0x32629244d24418820c2),(513,p 0x325a9244d24418820c2),(256,p 0x325a923cd24418820c2),(257,p 0x5a943491c318818c2)] ?_
  decide +kernel

theorem step117503 : Forces 13 101 11 [1,7,0,0,0,3,9,5,0,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63647 : Forces 13 101 10 [1,7,0,0,0,3,9,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117499⟩, step117500⟩, step117501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117502⟩, step117503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117504 : Forces 13 101 11 [1,7,0,0,0,3,0,5,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step187377 : Forces 13 101 12 [1,7,10,0,0,3,0,5,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step275481 : Forces 13 101 13 [1,7,10,11,0,3,0,5,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275482 : Forces 13 101 13 [1,7,10,11,12,3,0,5,9,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step275483 : Forces 13 101 13 [1,7,10,11,0,3,12,5,9,0,2,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step275484 : Forces 13 101 13 [1,7,10,11,0,3,0,5,9,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187378 : Forces 13 101 12 [1,7,10,11,0,3,0,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step275481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275482⟩, True.intro⟩, step275483⟩, True.intro⟩, True.intro⟩, step275484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187379 : Forces 13 101 12 [1,7,10,0,11,3,0,5,9,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step187380 : Forces 13 101 12 [1,7,10,0,0,3,11,5,9,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step187381 : Forces 13 101 12 [1,7,10,0,0,3,0,5,9,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117505 : Forces 13 101 11 [1,7,10,0,0,3,0,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step187377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187378⟩, step187379⟩, True.intro⟩, step187380⟩, True.intro⟩, True.intro⟩, step187381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187382 : Forces 13 101 12 [1,7,0,10,0,3,0,5,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275485 : Forces 13 101 13 [1,7,11,10,0,3,0,5,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step275486 : Forces 13 101 13 [1,7,11,10,12,3,0,5,9,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step275487 : Forces 13 101 13 [1,7,11,10,0,3,12,5,9,0,2,4] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step275488 : Forces 13 101 13 [1,7,11,10,0,3,0,5,9,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187383 : Forces 13 101 12 [1,7,11,10,0,3,0,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step275485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275486⟩, True.intro⟩, step275487⟩, True.intro⟩, True.intro⟩, step275488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187384 : Forces 13 101 12 [1,7,0,10,11,3,0,5,9,0,2,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step187385 : Forces 13 101 12 [1,7,0,10,0,3,11,5,9,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step187386 : Forces 13 101 12 [1,7,0,10,0,3,0,5,9,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117506 : Forces 13 101 11 [1,7,0,10,0,3,0,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step187382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187383⟩, True.intro⟩, step187384⟩, True.intro⟩, step187385⟩, True.intro⟩, True.intro⟩, step187386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187387 : Forces 13 101 12 [1,7,0,0,10,3,0,5,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step275489 : Forces 13 101 13 [1,7,11,0,10,3,0,5,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step275490 : Forces 13 101 13 [1,7,11,12,10,3,0,5,9,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c5245a904c839841ca)] ?_
  decide +kernel

theorem step275491 : Forces 13 101 13 [1,7,11,0,10,3,12,5,9,0,2,4] [] Required := by
  refine priced 15 [(1,p 0x326292314818a38c51888e41862083102)] ?_
  decide +kernel

theorem step275492 : Forces 13 101 13 [1,7,11,0,10,3,0,5,9,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187388 : Forces 13 101 12 [1,7,11,0,10,3,0,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step275489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275490⟩, True.intro⟩, True.intro⟩, step275491⟩, True.intro⟩, True.intro⟩, step275492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187389 : Forces 13 101 12 [1,7,0,11,10,3,0,5,9,0,2,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step187390 : Forces 13 101 12 [1,7,0,0,10,3,11,5,9,0,2,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step187391 : Forces 13 101 12 [1,7,0,0,10,3,0,5,9,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117507 : Forces 13 101 11 [1,7,0,0,10,3,0,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step187387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187388⟩, step187389⟩, True.intro⟩, True.intro⟩, step187390⟩, True.intro⟩, True.intro⟩, step187391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117508 : Forces 13 101 11 [1,7,0,0,0,3,10,5,9,0,2,4] [] Required := by
  refine priced 10003 [(182,p 0xc98a48c5205a8e4d134618830c2),(1000,p 0x64c5245a9044d2c418820c2),(273,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step117509 : Forces 13 101 11 [1,7,0,0,0,3,0,5,9,10,2,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step63648 : Forces 13 101 10 [1,7,0,0,0,3,0,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step117504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117505⟩, step117506⟩, step117507⟩, True.intro⟩, step117508⟩, True.intro⟩, True.intro⟩, step117509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117510 : Forces 13 101 11 [1,7,0,0,0,3,0,5,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step275493 : Forces 13 101 13 [1,7,10,0,0,3,0,5,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step361230 : Forces 13 101 14 [1,7,10,12,0,3,0,5,0,9,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step410023 : Forces 13 101 15 [1,7,10,12,13,3,0,5,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step410024 : Forces 13 101 15 [1,7,10,12,13,3,14,5,0,9,2,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step410025 : Forces 13 101 15 [1,7,10,12,13,3,0,5,14,9,2,4] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step361231 : Forces 13 101 14 [1,7,10,12,13,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step410023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410024⟩, True.intro⟩, step410025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361232 : Forces 13 101 14 [1,7,10,12,0,3,13,5,0,9,2,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step361233 : Forces 13 101 14 [1,7,10,12,0,3,0,5,13,9,2,4] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step275494 : Forces 13 101 13 [1,7,10,12,0,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step361230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361231⟩, True.intro⟩, step361232⟩, True.intro⟩, step361233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275495 : Forces 13 101 13 [1,7,10,0,12,3,0,5,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step275496 : Forces 13 101 13 [1,7,10,0,0,3,12,5,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step275497 : Forces 13 101 13 [1,7,10,0,0,3,0,5,12,9,2,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step187392 : Forces 13 101 12 [1,7,10,0,0,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step275493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275494⟩, step275495⟩, True.intro⟩, step275496⟩, True.intro⟩, step275497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117511 : Forces 13 101 11 [1,7,10,0,0,3,0,5,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step187392
  decide +kernel

theorem step275498 : Forces 13 101 13 [1,7,0,10,0,3,0,5,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step361234 : Forces 13 101 14 [1,7,12,10,0,3,0,5,0,9,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step410026 : Forces 13 101 15 [1,7,12,10,13,3,0,5,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step410027 : Forces 13 101 15 [1,7,12,10,13,3,14,5,0,9,2,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step410028 : Forces 13 101 15 [1,7,12,10,13,3,0,5,14,9,2,4] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step361235 : Forces 13 101 14 [1,7,12,10,13,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step410026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410027⟩, True.intro⟩, step410028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361236 : Forces 13 101 14 [1,7,12,10,0,3,13,5,0,9,2,4] [] Required := by
  refine priced 2 [(1,p 0x4c94a0314a)] ?_
  decide +kernel

theorem step361237 : Forces 13 101 14 [1,7,12,10,0,3,0,5,13,9,2,4] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step275499 : Forces 13 101 13 [1,7,12,10,0,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step361234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361235⟩, True.intro⟩, step361236⟩, True.intro⟩, step361237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275500 : Forces 13 101 13 [1,7,0,10,12,3,0,5,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step275501 : Forces 13 101 13 [1,7,0,10,0,3,12,5,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step275502 : Forces 13 101 13 [1,7,0,10,0,3,0,5,12,9,2,4] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step187393 : Forces 13 101 12 [1,7,0,10,0,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step275498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275499⟩, True.intro⟩, step275500⟩, True.intro⟩, step275501⟩, True.intro⟩, step275502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117512 : Forces 13 101 11 [1,7,0,10,0,3,0,5,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step187393
  decide +kernel

theorem step275503 : Forces 13 101 13 [1,7,0,0,10,3,0,5,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step410029 : Forces 13 101 15 [1,7,12,0,10,3,0,5,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445432 : Forces 13 101 17 [1,7,12,14,10,3,0,5,0,9,2,4] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445433 : Forces 13 101 17 [1,7,12,14,10,3,16,5,0,9,2,4] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step445434 : Forces 13 101 17 [1,7,12,14,10,3,0,5,16,9,2,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step434814 : Forces 13 101 16 [1,7,12,14,10,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step445432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445433⟩, True.intro⟩, step445434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410030 : Forces 13 101 15 [1,7,12,14,10,3,0,5,0,9,2,4] [] Required := by
  refine advance 9 12 ?_ step434814
  decide +kernel

theorem step410031 : Forces 13 101 15 [1,7,12,0,10,3,14,5,0,9,2,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step410032 : Forces 13 101 15 [1,7,12,0,10,3,0,5,14,9,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step361238 : Forces 13 101 14 [1,7,12,0,10,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step410029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410030⟩, True.intro⟩, True.intro⟩, step410031⟩, True.intro⟩, step410032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275504 : Forces 13 101 13 [1,7,12,0,10,3,0,5,0,9,2,4] [] Required := by
  refine advance 4 6 ?_ step361238
  decide +kernel

theorem step410033 : Forces 13 101 15 [1,7,0,12,10,3,0,5,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step410034 : Forces 13 101 15 [1,7,14,12,10,3,0,5,0,9,2,4] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step410035 : Forces 13 101 15 [1,7,0,12,10,3,14,5,0,9,2,4] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step410036 : Forces 13 101 15 [1,7,0,12,10,3,0,5,14,9,2,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step361239 : Forces 13 101 14 [1,7,0,12,10,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step410033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410035⟩, True.intro⟩, step410036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275505 : Forces 13 101 13 [1,7,0,12,10,3,0,5,0,9,2,4] [] Required := by
  refine advance 4 6 ?_ step361239
  decide +kernel

theorem step275506 : Forces 13 101 13 [1,7,0,0,10,3,12,5,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step275507 : Forces 13 101 13 [1,7,0,0,10,3,0,5,12,9,2,4] [] Required := by
  refine priced 9996 [(45,p 0x172ce61272913c618830c2),(128,p 0x172ce610729134618830c2),(45,p 0x1528e610728f34618830c2),(21,p 0x1120e610728f34418820c2),(12,p 0x1120e610728d24418820c2),(907,p 0x1120e60e728d24418820c2),(21,p 0x1120e60e728d24318818c2),(317,p 0x1120e60e728d1c318818c2),(66,p 0x89073091c318818c2),(140,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step187394 : Forces 13 101 12 [1,7,0,0,10,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step275503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275504⟩, step275505⟩, True.intro⟩, True.intro⟩, step275506⟩, True.intro⟩, step275507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117513 : Forces 13 101 11 [1,7,0,0,10,3,0,5,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step187394
  decide +kernel

theorem step117514 : Forces 13 101 11 [1,7,0,0,0,3,10,5,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step117515 : Forces 13 101 11 [1,7,0,0,0,3,0,5,10,9,2,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step63649 : Forces 13 101 10 [1,7,0,0,0,3,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step117510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117511⟩, step117512⟩, step117513⟩, True.intro⟩, step117514⟩, True.intro⟩, step117515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29948 : Forces 13 101 9 [1,7,0,0,0,3,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63644⟩, step63645⟩, step63646⟩, True.intro⟩, step63647⟩, True.intro⟩, step63648⟩, step63649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13787 : Forces 13 101 8 [1,7,0,0,0,3,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29948
  decide +kernel

end Pure13L101

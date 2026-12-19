import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step150771 : Forces 13 101 11 [1,7,0,0,0,4,9,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step230310 : Forces 13 101 12 [1,7,10,0,0,4,9,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step324358 : Forces 13 101 13 [1,7,10,11,0,4,9,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step324359 : Forces 13 101 13 [1,7,10,11,12,4,9,6,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0xca64a50),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step324360 : Forces 13 101 13 [1,7,10,11,0,4,9,6,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324361 : Forces 13 101 13 [1,7,10,11,0,4,9,6,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230311 : Forces 13 101 12 [1,7,10,11,0,4,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324360⟩, step324361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230312 : Forces 13 101 12 [1,7,10,0,11,4,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step230313 : Forces 13 101 12 [1,7,10,0,0,4,9,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step230314 : Forces 13 101 12 [1,7,10,0,0,4,9,6,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x1325281a2108)] ?_
  decide +kernel

theorem step150772 : Forces 13 101 11 [1,7,10,0,0,4,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230311⟩, step230312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230313⟩, step230314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230315 : Forces 13 101 12 [1,7,0,10,0,4,9,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step230316 : Forces 13 101 12 [1,7,11,10,0,4,9,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step230317 : Forces 13 101 12 [1,7,0,10,11,4,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step324362 : Forces 13 101 13 [1,7,0,10,0,4,9,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324363 : Forces 13 101 13 [1,7,12,10,0,4,9,6,11,0,3,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step324364 : Forces 13 101 13 [1,7,0,10,12,4,9,6,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step324365 : Forces 13 101 13 [1,7,0,10,0,4,9,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230318 : Forces 13 101 12 [1,7,0,10,0,4,9,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step324362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324363⟩, True.intro⟩, step324364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324366 : Forces 13 101 13 [1,7,0,10,0,4,9,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step324367 : Forces 13 101 13 [1,7,12,10,0,4,9,6,0,11,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step324368 : Forces 13 101 13 [1,7,0,10,12,4,9,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step324369 : Forces 13 101 13 [1,7,0,10,0,4,9,6,12,11,3,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step230319 : Forces 13 101 12 [1,7,0,10,0,4,9,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step324366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324367⟩, True.intro⟩, step324368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150773 : Forces 13 101 11 [1,7,0,10,0,4,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230316⟩, True.intro⟩, step230317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230318⟩, step230319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230320 : Forces 13 101 12 [1,7,0,0,10,4,9,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step230321 : Forces 13 101 12 [1,7,11,0,10,4,9,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step324370 : Forces 13 101 13 [1,7,0,11,10,4,9,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step324371 : Forces 13 101 13 [1,7,12,11,10,4,9,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step448658 : Forces 13 101 17 [1,7,0,11,10,4,9,6,12,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step448659 : Forces 13 101 17 [1,7,16,11,10,4,9,6,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step448660 : Forces 13 101 17 [1,7,0,11,10,4,9,6,12,16,3,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step442347 : Forces 13 101 16 [1,7,0,11,10,4,9,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step448658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426631 : Forces 13 101 15 [1,7,0,11,10,4,9,6,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step442347
  decide +kernel

theorem step391342 : Forces 13 101 14 [1,7,0,11,10,4,9,6,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426631
  decide +kernel

theorem step324372 : Forces 13 101 13 [1,7,0,11,10,4,9,6,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391342
  decide +kernel

theorem step324373 : Forces 13 101 13 [1,7,0,11,10,4,9,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step230322 : Forces 13 101 12 [1,7,0,11,10,4,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step324370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324372⟩, step324373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324374 : Forces 13 101 13 [1,7,0,0,10,4,9,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step324375 : Forces 13 101 13 [1,7,12,0,10,4,9,6,11,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step324376 : Forces 13 101 13 [1,7,0,12,10,4,9,6,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step324377 : Forces 13 101 13 [1,7,0,0,10,4,9,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230323 : Forces 13 101 12 [1,7,0,0,10,4,9,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step324374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324375⟩, step324376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230324 : Forces 13 101 12 [1,7,0,0,10,4,9,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150774 : Forces 13 101 11 [1,7,0,0,10,4,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230321⟩, step230322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230323⟩, step230324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230325 : Forces 13 101 12 [1,7,0,0,0,4,9,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step230326 : Forces 13 101 12 [1,7,11,0,0,4,9,6,10,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step324378 : Forces 13 101 13 [1,7,0,11,0,4,9,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324379 : Forces 13 101 13 [1,7,12,11,0,4,9,6,10,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step324380 : Forces 13 101 13 [1,7,0,11,12,4,9,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324381 : Forces 13 101 13 [1,7,0,11,0,4,9,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step230327 : Forces 13 101 12 [1,7,0,11,0,4,9,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step324378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324379⟩, True.intro⟩, step324380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230328 : Forces 13 101 12 [1,7,0,0,11,4,9,6,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step230329 : Forces 13 101 12 [1,7,0,0,0,4,9,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150775 : Forces 13 101 11 [1,7,0,0,0,4,9,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step230325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230326⟩, step230327⟩, step230328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150776 : Forces 13 101 11 [1,7,0,0,0,4,9,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step88475 : Forces 13 101 10 [1,7,0,0,0,4,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150772⟩, step150773⟩, step150774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150775⟩, step150776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150777 : Forces 13 101 11 [1,7,0,0,0,4,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step230330 : Forces 13 101 12 [1,7,10,0,0,4,0,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step324382 : Forces 13 101 13 [1,7,10,11,0,4,0,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step391343 : Forces 13 101 14 [1,7,10,11,12,4,0,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step391344 : Forces 13 101 14 [1,7,10,11,12,4,13,6,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step391345 : Forces 13 101 14 [1,7,10,11,12,4,0,6,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step324383 : Forces 13 101 13 [1,7,10,11,12,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step391343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391344⟩, True.intro⟩, True.intro⟩, step391345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324384 : Forces 13 101 13 [1,7,10,11,0,4,12,6,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step324385 : Forces 13 101 13 [1,7,10,11,0,4,0,6,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230331 : Forces 13 101 12 [1,7,10,11,0,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step324382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324383⟩, True.intro⟩, step324384⟩, True.intro⟩, True.intro⟩, step324385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230332 : Forces 13 101 12 [1,7,10,0,11,4,0,6,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step230333 : Forces 13 101 12 [1,7,10,0,0,4,11,6,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step230334 : Forces 13 101 12 [1,7,10,0,0,4,0,6,9,11,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step150778 : Forces 13 101 11 [1,7,10,0,0,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step230330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230331⟩, step230332⟩, True.intro⟩, step230333⟩, True.intro⟩, True.intro⟩, step230334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230335 : Forces 13 101 12 [1,7,0,10,0,4,0,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step324386 : Forces 13 101 13 [1,7,11,10,0,4,0,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step391346 : Forces 13 101 14 [1,7,11,10,12,4,0,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step391347 : Forces 13 101 14 [1,7,11,10,12,4,13,6,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step391348 : Forces 13 101 14 [1,7,11,10,12,4,0,6,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324387 : Forces 13 101 13 [1,7,11,10,12,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step391346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391347⟩, True.intro⟩, True.intro⟩, step391348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324388 : Forces 13 101 13 [1,7,11,10,0,4,12,6,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step324389 : Forces 13 101 13 [1,7,11,10,0,4,0,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step230336 : Forces 13 101 12 [1,7,11,10,0,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step324386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324387⟩, True.intro⟩, step324388⟩, True.intro⟩, True.intro⟩, step324389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230337 : Forces 13 101 12 [1,7,0,10,11,4,0,6,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step230338 : Forces 13 101 12 [1,7,0,10,0,4,11,6,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step230339 : Forces 13 101 12 [1,7,0,10,0,4,0,6,9,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150779 : Forces 13 101 11 [1,7,0,10,0,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step230335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230336⟩, True.intro⟩, step230337⟩, True.intro⟩, step230338⟩, True.intro⟩, True.intro⟩, step230339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230340 : Forces 13 101 12 [1,7,0,0,10,4,0,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step324390 : Forces 13 101 13 [1,7,11,0,10,4,0,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step391349 : Forces 13 101 14 [1,7,11,12,10,4,0,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step391350 : Forces 13 101 14 [1,7,11,12,10,4,13,6,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step391351 : Forces 13 101 14 [1,7,11,12,10,4,0,6,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324391 : Forces 13 101 13 [1,7,11,12,10,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step391349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391350⟩, True.intro⟩, True.intro⟩, step391351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324392 : Forces 13 101 13 [1,7,11,0,10,4,12,6,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step324393 : Forces 13 101 13 [1,7,11,0,10,4,0,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step230341 : Forces 13 101 12 [1,7,11,0,10,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step324390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324391⟩, True.intro⟩, True.intro⟩, step324392⟩, True.intro⟩, True.intro⟩, step324393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324394 : Forces 13 101 13 [1,7,0,11,10,4,0,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step391352 : Forces 13 101 14 [1,7,12,11,10,4,0,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step391353 : Forces 13 101 14 [1,7,12,11,10,4,13,6,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step391354 : Forces 13 101 14 [1,7,12,11,10,4,0,6,9,13,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step324395 : Forces 13 101 13 [1,7,12,11,10,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step391352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391353⟩, True.intro⟩, True.intro⟩, step391354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391355 : Forces 13 101 14 [1,7,0,11,10,4,12,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391356 : Forces 13 101 14 [1,7,13,11,10,4,12,6,9,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step391357 : Forces 13 101 14 [1,7,0,11,10,4,12,6,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step324396 : Forces 13 101 13 [1,7,0,11,10,4,12,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step391355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324397 : Forces 13 101 13 [1,7,0,11,10,4,0,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step230342 : Forces 13 101 12 [1,7,0,11,10,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step324394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324396⟩, True.intro⟩, True.intro⟩, step324397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230343 : Forces 13 101 12 [1,7,0,0,10,4,11,6,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step230344 : Forces 13 101 12 [1,7,0,0,10,4,0,6,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150780 : Forces 13 101 11 [1,7,0,0,10,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step230340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230341⟩, step230342⟩, True.intro⟩, True.intro⟩, step230343⟩, True.intro⟩, True.intro⟩, step230344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230345 : Forces 13 101 12 [1,7,0,0,0,4,10,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step324398 : Forces 13 101 13 [1,7,11,0,0,4,10,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step391358 : Forces 13 101 14 [1,7,11,12,0,4,10,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step391359 : Forces 13 101 14 [1,7,11,12,13,4,10,6,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step391360 : Forces 13 101 14 [1,7,11,12,0,4,10,6,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324399 : Forces 13 101 13 [1,7,11,12,0,4,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step391358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324400 : Forces 13 101 13 [1,7,11,0,12,4,10,6,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step324401 : Forces 13 101 13 [1,7,11,0,0,4,10,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step230346 : Forces 13 101 12 [1,7,11,0,0,4,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step324398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324399⟩, step324400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324402 : Forces 13 101 13 [1,7,0,11,0,4,10,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step324403 : Forces 13 101 13 [1,7,12,11,0,4,10,6,9,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step324404 : Forces 13 101 13 [1,7,0,11,12,4,10,6,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step324405 : Forces 13 101 13 [1,7,0,11,0,4,10,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step230347 : Forces 13 101 12 [1,7,0,11,0,4,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step324402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324403⟩, True.intro⟩, step324404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230348 : Forces 13 101 12 [1,7,0,0,11,4,10,6,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step230349 : Forces 13 101 12 [1,7,0,0,0,4,10,6,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step150781 : Forces 13 101 11 [1,7,0,0,0,4,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step230345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230346⟩, step230347⟩, step230348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150782 : Forces 13 101 11 [1,7,0,0,0,4,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88476 : Forces 13 101 10 [1,7,0,0,0,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step150777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150778⟩, step150779⟩, step150780⟩, True.intro⟩, step150781⟩, True.intro⟩, True.intro⟩, step150782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150783 : Forces 13 101 11 [1,7,0,0,0,4,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step230350 : Forces 13 101 12 [1,7,10,0,0,4,0,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step391361 : Forces 13 101 14 [1,7,10,11,0,4,0,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step391362 : Forces 13 101 14 [1,7,10,11,13,4,0,6,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step391363 : Forces 13 101 14 [1,7,10,11,0,4,13,6,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step391364 : Forces 13 101 14 [1,7,10,11,0,4,0,6,13,9,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step324406 : Forces 13 101 13 [1,7,10,11,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step391361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391362⟩, True.intro⟩, step391363⟩, True.intro⟩, step391364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230351 : Forces 13 101 12 [1,7,10,11,0,4,0,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step324406
  decide +kernel

theorem step230352 : Forces 13 101 12 [1,7,10,0,11,4,0,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step230353 : Forces 13 101 12 [1,7,10,0,0,4,11,6,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step230354 : Forces 13 101 12 [1,7,10,0,0,4,0,6,11,9,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step150784 : Forces 13 101 11 [1,7,10,0,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step230350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230351⟩, step230352⟩, True.intro⟩, step230353⟩, True.intro⟩, step230354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230355 : Forces 13 101 12 [1,7,0,10,0,4,0,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step391365 : Forces 13 101 14 [1,7,11,10,0,4,0,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step442348 : Forces 13 101 16 [1,7,11,10,13,4,0,6,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442349 : Forces 13 101 16 [1,7,11,10,13,4,15,6,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step442350 : Forces 13 101 16 [1,7,11,10,13,4,0,6,15,9,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step426632 : Forces 13 101 15 [1,7,11,10,13,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step442348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442349⟩, True.intro⟩, step442350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391366 : Forces 13 101 14 [1,7,11,10,13,4,0,6,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426632
  decide +kernel

theorem step391367 : Forces 13 101 14 [1,7,11,10,0,4,13,6,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step391368 : Forces 13 101 14 [1,7,11,10,0,4,0,6,13,9,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step324407 : Forces 13 101 13 [1,7,11,10,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step391365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391366⟩, True.intro⟩, step391367⟩, True.intro⟩, step391368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230356 : Forces 13 101 12 [1,7,11,10,0,4,0,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step324407
  decide +kernel

theorem step391369 : Forces 13 101 14 [1,7,0,10,11,4,0,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step391370 : Forces 13 101 14 [1,7,13,10,11,4,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step448661 : Forces 13 101 17 [1,7,0,10,11,4,13,6,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448662 : Forces 13 101 17 [1,7,16,10,11,4,13,6,0,9,3,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step448663 : Forces 13 101 17 [1,7,0,10,11,4,13,6,16,9,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step442351 : Forces 13 101 16 [1,7,0,10,11,4,13,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step448661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426633 : Forces 13 101 15 [1,7,0,10,11,4,13,6,0,9,3,2] [] Required := by
  refine advance 4 6 ?_ step442351
  decide +kernel

theorem step391371 : Forces 13 101 14 [1,7,0,10,11,4,13,6,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426633
  decide +kernel

theorem step391372 : Forces 13 101 14 [1,7,0,10,11,4,0,6,13,9,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step324408 : Forces 13 101 13 [1,7,0,10,11,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step391369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391371⟩, True.intro⟩, step391372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230357 : Forces 13 101 12 [1,7,0,10,11,4,0,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step324408
  decide +kernel

theorem step391373 : Forces 13 101 14 [1,7,0,10,0,4,11,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step391374 : Forces 13 101 14 [1,7,13,10,0,4,11,6,0,9,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step391375 : Forces 13 101 14 [1,7,0,10,13,4,11,6,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step391376 : Forces 13 101 14 [1,7,0,10,0,4,11,6,13,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step324409 : Forces 13 101 13 [1,7,0,10,0,4,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step391373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391374⟩, True.intro⟩, step391375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230358 : Forces 13 101 12 [1,7,0,10,0,4,11,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step324409
  decide +kernel

theorem step230359 : Forces 13 101 12 [1,7,0,10,0,4,0,6,11,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step150785 : Forces 13 101 11 [1,7,0,10,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step230355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230356⟩, True.intro⟩, step230357⟩, True.intro⟩, step230358⟩, True.intro⟩, step230359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150786 : Forces 13 101 11 [1,7,0,0,10,4,0,6,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step150787 : Forces 13 101 11 [1,7,0,0,0,4,10,6,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step150788 : Forces 13 101 11 [1,7,0,0,0,4,0,6,10,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step88477 : Forces 13 101 10 [1,7,0,0,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step150783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150784⟩, step150785⟩, step150786⟩, True.intro⟩, step150787⟩, True.intro⟩, step150788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

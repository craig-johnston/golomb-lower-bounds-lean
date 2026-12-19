import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46368 : Forces 13 101 9 [3,1,0,0,0,5,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46369 : Forces 13 101 9 [3,1,8,0,0,5,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step159471 : Forces 13 101 11 [3,1,0,8,0,5,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159472 : Forces 13 101 11 [3,1,10,8,0,5,0,0,6,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step243467 : Forces 13 101 12 [3,1,0,8,10,5,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243468 : Forces 13 101 12 [3,1,11,8,10,5,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339326 : Forces 13 101 13 [3,1,0,8,10,5,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339327 : Forces 13 101 13 [3,1,12,8,10,5,11,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339328 : Forces 13 101 13 [3,1,0,8,10,5,11,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step339329 : Forces 13 101 13 [3,1,0,8,10,5,11,0,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step243469 : Forces 13 101 12 [3,1,0,8,10,5,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step339326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339328⟩, True.intro⟩, step339329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339330 : Forces 13 101 13 [3,1,0,8,10,5,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339331 : Forces 13 101 13 [3,1,12,8,10,5,0,11,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step339332 : Forces 13 101 13 [3,1,0,8,10,5,12,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step339333 : Forces 13 101 13 [3,1,0,8,10,5,0,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step243470 : Forces 13 101 12 [3,1,0,8,10,5,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step339330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339332⟩, True.intro⟩, True.intro⟩, step339333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243471 : Forces 13 101 12 [3,1,0,8,10,5,0,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step159473 : Forces 13 101 11 [3,1,0,8,10,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step243467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243469⟩, step243470⟩, True.intro⟩, step243471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243472 : Forces 13 101 12 [3,1,0,8,0,5,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243473 : Forces 13 101 12 [3,1,11,8,0,5,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339334 : Forces 13 101 13 [3,1,0,8,11,5,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339335 : Forces 13 101 13 [3,1,12,8,11,5,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step398644 : Forces 13 101 14 [3,1,0,8,11,5,10,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398645 : Forces 13 101 14 [3,1,13,8,11,5,10,12,6,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step398646 : Forces 13 101 14 [3,1,0,8,11,5,10,12,6,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step339336 : Forces 13 101 13 [3,1,0,8,11,5,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step398644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339337 : Forces 13 101 13 [3,1,0,8,11,5,10,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step243474 : Forces 13 101 12 [3,1,0,8,11,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step339334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339336⟩, True.intro⟩, step339337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339338 : Forces 13 101 13 [3,1,0,8,0,5,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339339 : Forces 13 101 13 [3,1,12,8,0,5,10,11,6,0,7,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step339340 : Forces 13 101 13 [3,1,0,8,12,5,10,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339341 : Forces 13 101 13 [3,1,0,8,0,5,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step243475 : Forces 13 101 12 [3,1,0,8,0,5,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step339338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339339⟩, True.intro⟩, step339340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339342 : Forces 13 101 13 [3,1,0,8,0,5,10,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339343 : Forces 13 101 13 [3,1,12,8,0,5,10,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step339344 : Forces 13 101 13 [3,1,0,8,12,5,10,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step339345 : Forces 13 101 13 [3,1,0,8,0,5,10,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243476 : Forces 13 101 12 [3,1,0,8,0,5,10,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step339342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339343⟩, True.intro⟩, step339344⟩, True.intro⟩, True.intro⟩, step339345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159474 : Forces 13 101 11 [3,1,0,8,0,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step243472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243473⟩, True.intro⟩, step243474⟩, True.intro⟩, True.intro⟩, step243475⟩, True.intro⟩, step243476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243477 : Forces 13 101 12 [3,1,0,8,0,5,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step398647 : Forces 13 101 14 [3,1,11,8,0,5,0,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step398648 : Forces 13 101 14 [3,1,11,8,13,5,0,10,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step398649 : Forces 13 101 14 [3,1,11,8,0,5,13,10,6,0,7,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step398650 : Forces 13 101 14 [3,1,11,8,0,5,0,10,6,13,7,2] [] Required := by
  refine collision 1 4 9 11 20 ?_
  decide +kernel

theorem step339346 : Forces 13 101 13 [3,1,11,8,0,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step398647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398648⟩, True.intro⟩, step398649⟩, True.intro⟩, True.intro⟩, step398650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243478 : Forces 13 101 12 [3,1,11,8,0,5,0,10,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step339346
  decide +kernel

theorem step243479 : Forces 13 101 12 [3,1,0,8,11,5,0,10,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243480 : Forces 13 101 12 [3,1,0,8,0,5,11,10,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step243481 : Forces 13 101 12 [3,1,0,8,0,5,0,10,6,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159475 : Forces 13 101 11 [3,1,0,8,0,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step243477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243478⟩, True.intro⟩, step243479⟩, True.intro⟩, step243480⟩, True.intro⟩, True.intro⟩, step243481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243482 : Forces 13 101 12 [3,1,0,8,0,5,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243483 : Forces 13 101 12 [3,1,11,8,0,5,0,0,6,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step243484 : Forces 13 101 12 [3,1,0,8,11,5,0,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step243485 : Forces 13 101 12 [3,1,0,8,0,5,11,0,6,10,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step243486 : Forces 13 101 12 [3,1,0,8,0,5,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159476 : Forces 13 101 11 [3,1,0,8,0,5,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step243482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243483⟩, True.intro⟩, step243484⟩, True.intro⟩, step243485⟩, step243486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95111 : Forces 13 101 10 [3,1,0,8,0,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step159471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159472⟩, True.intro⟩, step159473⟩, True.intro⟩, step159474⟩, step159475⟩, True.intro⟩, step159476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46370 : Forces 13 101 9 [3,1,0,8,0,5,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95111
  decide +kernel

theorem step159477 : Forces 13 101 11 [3,1,0,0,8,5,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step159478 : Forces 13 101 11 [3,1,10,0,8,5,0,0,6,0,7,2] [] Required := by
  refine priced 9998 [(714,p 0x19314932992730839478c41862083102),(715,p 0x529444739c2108),(2142,p 0x294a2239ce),(715,p 0xa52839ce)] ?_
  decide +kernel

theorem step243487 : Forces 13 101 12 [3,1,0,10,8,5,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243488 : Forces 13 101 12 [3,1,11,10,8,5,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step339347 : Forces 13 101 13 [3,1,0,10,8,5,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339348 : Forces 13 101 13 [3,1,12,10,8,5,11,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339349 : Forces 13 101 13 [3,1,0,10,8,5,11,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step339350 : Forces 13 101 13 [3,1,0,10,8,5,11,0,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step243489 : Forces 13 101 12 [3,1,0,10,8,5,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step339347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339349⟩, True.intro⟩, step339350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339351 : Forces 13 101 13 [3,1,0,10,8,5,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339352 : Forces 13 101 13 [3,1,12,10,8,5,0,11,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step339353 : Forces 13 101 13 [3,1,0,10,8,5,12,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step339354 : Forces 13 101 13 [3,1,0,10,8,5,0,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step243490 : Forces 13 101 12 [3,1,0,10,8,5,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step339351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339353⟩, True.intro⟩, True.intro⟩, step339354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243491 : Forces 13 101 12 [3,1,0,10,8,5,0,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step159479 : Forces 13 101 11 [3,1,0,10,8,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step243487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243489⟩, step243490⟩, True.intro⟩, step243491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243492 : Forces 13 101 12 [3,1,0,0,8,5,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243493 : Forces 13 101 12 [3,1,11,0,8,5,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339355 : Forces 13 101 13 [3,1,0,11,8,5,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339356 : Forces 13 101 13 [3,1,12,11,8,5,10,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step339357 : Forces 13 101 13 [3,1,0,11,8,5,10,12,6,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step339358 : Forces 13 101 13 [3,1,0,11,8,5,10,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step243494 : Forces 13 101 12 [3,1,0,11,8,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step339355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339357⟩, True.intro⟩, step339358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339359 : Forces 13 101 13 [3,1,0,0,8,5,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339360 : Forces 13 101 13 [3,1,12,0,8,5,10,11,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step339361 : Forces 13 101 13 [3,1,0,12,8,5,10,11,6,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step339362 : Forces 13 101 13 [3,1,0,0,8,5,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step243495 : Forces 13 101 12 [3,1,0,0,8,5,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step339359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339360⟩, step339361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243496 : Forces 13 101 12 [3,1,0,0,8,5,10,0,6,11,7,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step159480 : Forces 13 101 11 [3,1,0,0,8,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step243492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243493⟩, step243494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243495⟩, True.intro⟩, step243496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243497 : Forces 13 101 12 [3,1,0,0,8,5,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243498 : Forces 13 101 12 [3,1,11,0,8,5,0,10,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step339363 : Forces 13 101 13 [3,1,0,11,8,5,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339364 : Forces 13 101 13 [3,1,12,11,8,5,0,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339365 : Forces 13 101 13 [3,1,0,11,8,5,12,10,6,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step339366 : Forces 13 101 13 [3,1,0,11,8,5,0,10,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step243499 : Forces 13 101 12 [3,1,0,11,8,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step339363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339365⟩, True.intro⟩, True.intro⟩, step339366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243500 : Forces 13 101 12 [3,1,0,0,8,5,11,10,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step339367 : Forces 13 101 13 [3,1,0,0,8,5,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step339368 : Forces 13 101 13 [3,1,12,0,8,5,0,10,6,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339369 : Forces 13 101 13 [3,1,0,12,8,5,0,10,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step339370 : Forces 13 101 13 [3,1,0,0,8,5,12,10,6,11,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step243501 : Forces 13 101 12 [3,1,0,0,8,5,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step339367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339368⟩, step339369⟩, True.intro⟩, True.intro⟩, step339370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159481 : Forces 13 101 11 [3,1,0,0,8,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step243497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243498⟩, step243499⟩, True.intro⟩, True.intro⟩, step243500⟩, True.intro⟩, True.intro⟩, step243501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243502 : Forces 13 101 12 [3,1,0,0,8,5,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step243503 : Forces 13 101 12 [3,1,11,0,8,5,0,0,6,10,7,2] [] Required := by
  refine priced 9999 [(714,p 0x1344739868841842082102),(2143,p 0x134473982908),(714,p 0x133c73982908)] ?_
  decide +kernel

theorem step243504 : Forces 13 101 12 [3,1,0,11,8,5,0,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step243505 : Forces 13 101 12 [3,1,0,0,8,5,11,0,6,10,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step243506 : Forces 13 101 12 [3,1,0,0,8,5,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159482 : Forces 13 101 11 [3,1,0,0,8,5,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step243502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243503⟩, step243504⟩, True.intro⟩, True.intro⟩, step243505⟩, step243506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95112 : Forces 13 101 10 [3,1,0,0,8,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step159477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159478⟩, step159479⟩, True.intro⟩, True.intro⟩, step159480⟩, step159481⟩, True.intro⟩, step159482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46371 : Forces 13 101 9 [3,1,0,0,8,5,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95112
  decide +kernel

theorem step159483 : Forces 13 101 11 [3,1,0,0,0,5,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step159484 : Forces 13 101 11 [3,1,10,0,0,5,8,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step243507 : Forces 13 101 12 [3,1,0,10,0,5,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243508 : Forces 13 101 12 [3,1,11,10,0,5,8,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step339371 : Forces 13 101 13 [3,1,0,10,11,5,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339372 : Forces 13 101 13 [3,1,12,10,11,5,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339373 : Forces 13 101 13 [3,1,0,10,11,5,8,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339374 : Forces 13 101 13 [3,1,0,10,11,5,8,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step243509 : Forces 13 101 12 [3,1,0,10,11,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step339371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339373⟩, True.intro⟩, step339374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339375 : Forces 13 101 13 [3,1,0,10,0,5,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339376 : Forces 13 101 13 [3,1,12,10,0,5,8,11,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339377 : Forces 13 101 13 [3,1,0,10,12,5,8,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339378 : Forces 13 101 13 [3,1,0,10,0,5,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step243510 : Forces 13 101 12 [3,1,0,10,0,5,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step339375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339376⟩, True.intro⟩, step339377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339379 : Forces 13 101 13 [3,1,0,10,0,5,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339380 : Forces 13 101 13 [3,1,12,10,0,5,8,0,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step339381 : Forces 13 101 13 [3,1,0,10,12,5,8,0,6,11,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step339382 : Forces 13 101 13 [3,1,0,10,0,5,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243511 : Forces 13 101 12 [3,1,0,10,0,5,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step339379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339380⟩, True.intro⟩, step339381⟩, True.intro⟩, True.intro⟩, step339382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159485 : Forces 13 101 11 [3,1,0,10,0,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step243507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243508⟩, True.intro⟩, step243509⟩, True.intro⟩, True.intro⟩, step243510⟩, True.intro⟩, step243511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243512 : Forces 13 101 12 [3,1,0,0,10,5,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243513 : Forces 13 101 12 [3,1,11,0,10,5,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339383 : Forces 13 101 13 [3,1,0,11,10,5,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339384 : Forces 13 101 13 [3,1,12,11,10,5,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339385 : Forces 13 101 13 [3,1,0,11,10,5,8,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339386 : Forces 13 101 13 [3,1,0,11,10,5,8,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step243514 : Forces 13 101 12 [3,1,0,11,10,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step339383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339385⟩, True.intro⟩, step339386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339387 : Forces 13 101 13 [3,1,0,0,10,5,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339388 : Forces 13 101 13 [3,1,12,0,10,5,8,11,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step339389 : Forces 13 101 13 [3,1,0,12,10,5,8,11,6,0,7,2] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step339390 : Forces 13 101 13 [3,1,0,0,10,5,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step243515 : Forces 13 101 12 [3,1,0,0,10,5,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step339387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339388⟩, step339389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339391 : Forces 13 101 13 [3,1,0,0,10,5,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step339392 : Forces 13 101 13 [3,1,12,0,10,5,8,0,6,11,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step430126 : Forces 13 101 15 [3,1,0,12,10,5,8,0,6,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step430127 : Forces 13 101 15 [3,1,14,12,10,5,8,0,6,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step430128 : Forces 13 101 15 [3,1,0,12,10,5,8,14,6,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step398651 : Forces 13 101 14 [3,1,0,12,10,5,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step430126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339393 : Forces 13 101 13 [3,1,0,12,10,5,8,0,6,11,7,2] [] Required := by
  refine advance 5 7 ?_ step398651
  decide +kernel

theorem step339394 : Forces 13 101 13 [3,1,0,0,10,5,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243516 : Forces 13 101 12 [3,1,0,0,10,5,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step339391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339392⟩, step339393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159486 : Forces 13 101 11 [3,1,0,0,10,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step243512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243513⟩, step243514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243515⟩, True.intro⟩, step243516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243517 : Forces 13 101 12 [3,1,0,0,0,5,8,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step243518 : Forces 13 101 12 [3,1,11,0,0,5,8,10,6,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x1931491e68841842082102),(1,p 0x2d4a1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step339395 : Forces 13 101 13 [3,1,0,11,0,5,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339396 : Forces 13 101 13 [3,1,12,11,0,5,8,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339397 : Forces 13 101 13 [3,1,0,11,12,5,8,10,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step339398 : Forces 13 101 13 [3,1,0,11,0,5,8,10,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step243519 : Forces 13 101 12 [3,1,0,11,0,5,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step339395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339396⟩, True.intro⟩, step339397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243520 : Forces 13 101 12 [3,1,0,0,11,5,8,10,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243521 : Forces 13 101 12 [3,1,0,0,0,5,8,10,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step159487 : Forces 13 101 11 [3,1,0,0,0,5,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step243517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243518⟩, step243519⟩, step243520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243522 : Forces 13 101 12 [3,1,0,0,0,5,8,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step243523 : Forces 13 101 12 [3,1,11,0,0,5,8,0,6,10,7,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step243524 : Forces 13 101 12 [3,1,0,11,0,5,8,0,6,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step243525 : Forces 13 101 12 [3,1,0,0,11,5,8,0,6,10,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step243526 : Forces 13 101 12 [3,1,0,0,0,5,8,11,6,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step159488 : Forces 13 101 11 [3,1,0,0,0,5,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step243522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243523⟩, step243524⟩, step243525⟩, True.intro⟩, True.intro⟩, step243526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95113 : Forces 13 101 10 [3,1,0,0,0,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step159483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159484⟩, step159485⟩, step159486⟩, True.intro⟩, True.intro⟩, step159487⟩, True.intro⟩, step159488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46372 : Forces 13 101 9 [3,1,0,0,0,5,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95113
  decide +kernel

theorem step159489 : Forces 13 101 11 [3,1,0,0,0,5,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step159490 : Forces 13 101 11 [3,1,10,0,0,5,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step243527 : Forces 13 101 12 [3,1,0,10,0,5,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step398652 : Forces 13 101 14 [3,1,11,10,0,5,0,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step398653 : Forces 13 101 14 [3,1,11,10,13,5,0,8,6,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step398654 : Forces 13 101 14 [3,1,11,10,0,5,13,8,6,0,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step398655 : Forces 13 101 14 [3,1,11,10,0,5,0,8,6,13,7,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step339399 : Forces 13 101 13 [3,1,11,10,0,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step398652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398653⟩, True.intro⟩, step398654⟩, True.intro⟩, True.intro⟩, step398655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243528 : Forces 13 101 12 [3,1,11,10,0,5,0,8,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step339399
  decide +kernel

theorem step339400 : Forces 13 101 13 [3,1,0,10,11,5,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339401 : Forces 13 101 13 [3,1,12,10,11,5,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339402 : Forces 13 101 13 [3,1,0,10,11,5,12,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339403 : Forces 13 101 13 [3,1,0,10,11,5,0,8,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step243529 : Forces 13 101 12 [3,1,0,10,11,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step339400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339402⟩, True.intro⟩, True.intro⟩, step339403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339404 : Forces 13 101 13 [3,1,0,10,0,5,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339405 : Forces 13 101 13 [3,1,12,10,0,5,11,8,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339406 : Forces 13 101 13 [3,1,0,10,12,5,11,8,6,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step339407 : Forces 13 101 13 [3,1,0,10,0,5,11,8,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step243530 : Forces 13 101 12 [3,1,0,10,0,5,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step339404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339405⟩, True.intro⟩, step339406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243531 : Forces 13 101 12 [3,1,0,10,0,5,0,8,6,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159491 : Forces 13 101 11 [3,1,0,10,0,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step243527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243528⟩, True.intro⟩, step243529⟩, True.intro⟩, step243530⟩, True.intro⟩, True.intro⟩, step243531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243532 : Forces 13 101 12 [3,1,0,0,10,5,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243533 : Forces 13 101 12 [3,1,11,0,10,5,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339408 : Forces 13 101 13 [3,1,0,11,10,5,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339409 : Forces 13 101 13 [3,1,12,11,10,5,0,8,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step339410 : Forces 13 101 13 [3,1,0,11,10,5,12,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step339411 : Forces 13 101 13 [3,1,0,11,10,5,0,8,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step243534 : Forces 13 101 12 [3,1,0,11,10,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step339408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339410⟩, True.intro⟩, True.intro⟩, step339411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339412 : Forces 13 101 13 [3,1,0,0,10,5,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339413 : Forces 13 101 13 [3,1,12,0,10,5,11,8,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339414 : Forces 13 101 13 [3,1,0,12,10,5,11,8,6,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step339415 : Forces 13 101 13 [3,1,0,0,10,5,11,8,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step243535 : Forces 13 101 12 [3,1,0,0,10,5,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step339412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339413⟩, step339414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243536 : Forces 13 101 12 [3,1,0,0,10,5,0,8,6,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step159492 : Forces 13 101 11 [3,1,0,0,10,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step243532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243533⟩, step243534⟩, True.intro⟩, True.intro⟩, step243535⟩, True.intro⟩, True.intro⟩, step243536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243537 : Forces 13 101 12 [3,1,0,0,0,5,10,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step243538 : Forces 13 101 12 [3,1,11,0,0,5,10,8,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339416 : Forces 13 101 13 [3,1,0,11,0,5,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339417 : Forces 13 101 13 [3,1,12,11,0,5,10,8,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step339418 : Forces 13 101 13 [3,1,0,11,12,5,10,8,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step339419 : Forces 13 101 13 [3,1,0,11,0,5,10,8,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step243539 : Forces 13 101 12 [3,1,0,11,0,5,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step339416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339417⟩, True.intro⟩, step339418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339420 : Forces 13 101 13 [3,1,0,0,11,5,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339421 : Forces 13 101 13 [3,1,12,0,11,5,10,8,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339422 : Forces 13 101 13 [3,1,0,12,11,5,10,8,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step339423 : Forces 13 101 13 [3,1,0,0,11,5,10,8,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step243540 : Forces 13 101 12 [3,1,0,0,11,5,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step339420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339421⟩, step339422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243541 : Forces 13 101 12 [3,1,0,0,0,5,10,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step159493 : Forces 13 101 11 [3,1,0,0,0,5,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step243537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243538⟩, step243539⟩, step243540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159494 : Forces 13 101 11 [3,1,0,0,0,5,0,8,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95114 : Forces 13 101 10 [3,1,0,0,0,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step159489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159490⟩, step159491⟩, step159492⟩, True.intro⟩, step159493⟩, True.intro⟩, True.intro⟩, step159494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46373 : Forces 13 101 9 [3,1,0,0,0,5,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95114
  decide +kernel

theorem step46374 : Forces 13 101 9 [3,1,0,0,0,5,0,0,6,8,7,2] [] Required := by
  refine priced 9 [(1,p 0xaa641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20330 : Forces 13 101 8 [3,1,0,0,0,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step46368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46369⟩, step46370⟩, step46371⟩, True.intro⟩, step46372⟩, step46373⟩, True.intro⟩, step46374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20331 : Forces 13 101 8 [3,1,0,0,0,5,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20332 : Forces 13 101 8 [3,1,7,0,0,5,0,0,0,6,0,2] [] Required := by
  refine priced 10001 [(417,p 0xc98b51965528e62278c41862083102),(46,p 0xc98b51965524e62278c41862083102),(231,p 0xc98b51555120e61e58841842082102),(139,p 0xc98b51555120e61a58841842082102),(232,p 0xc98b5154d120e61a58841842082102),(370,p 0xc98b5154d11ce61a2108),(602,p 0xc98b51544f1ce61a2108)] ?_
  decide +kernel

end Pure13L101

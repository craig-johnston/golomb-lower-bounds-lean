import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step67771 : Forces 13 101 10 [1,3,0,5,0,0,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step67772 : Forces 13 101 10 [1,3,9,5,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step123980 : Forces 13 101 11 [1,3,0,5,9,0,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step123981 : Forces 13 101 11 [1,3,10,5,9,0,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step197849 : Forces 13 101 12 [1,3,0,5,9,10,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197850 : Forces 13 101 12 [1,3,11,5,9,10,0,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step287331 : Forces 13 101 13 [1,3,0,5,9,10,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287332 : Forces 13 101 13 [1,3,12,5,9,10,11,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step287333 : Forces 13 101 13 [1,3,0,5,9,10,11,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step287334 : Forces 13 101 13 [1,3,0,5,9,10,11,0,7,12,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step197851 : Forces 13 101 12 [1,3,0,5,9,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step287331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287333⟩, True.intro⟩, step287334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287335 : Forces 13 101 13 [1,3,0,5,9,10,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287336 : Forces 13 101 13 [1,3,12,5,9,10,0,11,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step367454 : Forces 13 101 14 [1,3,0,5,9,10,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367455 : Forces 13 101 14 [1,3,13,5,9,10,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step367456 : Forces 13 101 14 [1,3,0,5,9,10,12,11,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step287337 : Forces 13 101 13 [1,3,0,5,9,10,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step367454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287338 : Forces 13 101 13 [1,3,0,5,9,10,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197852 : Forces 13 101 12 [1,3,0,5,9,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step287335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287337⟩, True.intro⟩, True.intro⟩, step287338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197853 : Forces 13 101 12 [1,3,0,5,9,10,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step123982 : Forces 13 101 11 [1,3,0,5,9,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step197849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197851⟩, step197852⟩, True.intro⟩, step197853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197854 : Forces 13 101 12 [1,3,0,5,9,0,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197855 : Forces 13 101 12 [1,3,11,5,9,0,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step287339 : Forces 13 101 13 [1,3,0,5,9,11,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287340 : Forces 13 101 13 [1,3,12,5,9,11,10,0,7,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step367457 : Forces 13 101 14 [1,3,0,5,9,11,10,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367458 : Forces 13 101 14 [1,3,13,5,9,11,10,12,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step367459 : Forces 13 101 14 [1,3,0,5,9,11,10,12,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step287341 : Forces 13 101 13 [1,3,0,5,9,11,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step367457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287342 : Forces 13 101 13 [1,3,0,5,9,11,10,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197856 : Forces 13 101 12 [1,3,0,5,9,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step287339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287341⟩, True.intro⟩, step287342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287343 : Forces 13 101 13 [1,3,0,5,9,0,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287344 : Forces 13 101 13 [1,3,12,5,9,0,10,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step287345 : Forces 13 101 13 [1,3,0,5,9,12,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step287346 : Forces 13 101 13 [1,3,0,5,9,0,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197857 : Forces 13 101 12 [1,3,0,5,9,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step287343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287344⟩, True.intro⟩, True.intro⟩, step287345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287347 : Forces 13 101 13 [1,3,0,5,9,0,10,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287348 : Forces 13 101 13 [1,3,12,5,9,0,10,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287349 : Forces 13 101 13 [1,3,0,5,9,12,10,0,7,11,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step287350 : Forces 13 101 13 [1,3,0,5,9,0,10,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step197858 : Forces 13 101 12 [1,3,0,5,9,0,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step287347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287348⟩, True.intro⟩, True.intro⟩, step287349⟩, True.intro⟩, step287350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123983 : Forces 13 101 11 [1,3,0,5,9,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step197854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197855⟩, True.intro⟩, True.intro⟩, step197856⟩, True.intro⟩, step197857⟩, True.intro⟩, step197858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197859 : Forces 13 101 12 [1,3,0,5,9,0,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197860 : Forces 13 101 12 [1,3,11,5,9,0,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step287351 : Forces 13 101 13 [1,3,0,5,9,11,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287352 : Forces 13 101 13 [1,3,12,5,9,11,0,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step367460 : Forces 13 101 14 [1,3,0,5,9,11,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367461 : Forces 13 101 14 [1,3,13,5,9,11,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367462 : Forces 13 101 14 [1,3,0,5,9,11,12,10,7,13,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step287353 : Forces 13 101 13 [1,3,0,5,9,11,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step367460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287354 : Forces 13 101 13 [1,3,0,5,9,11,0,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197861 : Forces 13 101 12 [1,3,0,5,9,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step287351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287353⟩, True.intro⟩, True.intro⟩, step287354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287355 : Forces 13 101 13 [1,3,0,5,9,0,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287356 : Forces 13 101 13 [1,3,12,5,9,0,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step287357 : Forces 13 101 13 [1,3,0,5,9,12,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step367463 : Forces 13 101 14 [1,3,0,5,9,0,11,10,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step367464 : Forces 13 101 14 [1,3,13,5,9,0,11,10,7,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step367465 : Forces 13 101 14 [1,3,0,5,9,13,11,10,7,12,6,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step287358 : Forces 13 101 13 [1,3,0,5,9,0,11,10,7,12,6,2] [] Required := by
  refine splitGap ?_ step367463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367464⟩, True.intro⟩, True.intro⟩, step367465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197862 : Forces 13 101 12 [1,3,0,5,9,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step287355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287356⟩, True.intro⟩, True.intro⟩, step287357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197863 : Forces 13 101 12 [1,3,0,5,9,0,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123984 : Forces 13 101 11 [1,3,0,5,9,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step197859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197860⟩, True.intro⟩, True.intro⟩, step197861⟩, step197862⟩, True.intro⟩, True.intro⟩, step197863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197864 : Forces 13 101 12 [1,3,0,5,9,0,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step197865 : Forces 13 101 12 [1,3,11,5,9,0,0,0,7,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197866 : Forces 13 101 12 [1,3,0,5,9,11,0,0,7,10,6,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step287359 : Forces 13 101 13 [1,3,0,5,9,0,11,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287360 : Forces 13 101 13 [1,3,12,5,9,0,11,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step287361 : Forces 13 101 13 [1,3,0,5,9,12,11,0,7,10,6,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step287362 : Forces 13 101 13 [1,3,0,5,9,0,11,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197867 : Forces 13 101 12 [1,3,0,5,9,0,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step287359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287360⟩, True.intro⟩, True.intro⟩, step287361⟩, True.intro⟩, step287362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197868 : Forces 13 101 12 [1,3,0,5,9,0,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123985 : Forces 13 101 11 [1,3,0,5,9,0,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step197864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197865⟩, True.intro⟩, True.intro⟩, step197866⟩, step197867⟩, step197868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67773 : Forces 13 101 10 [1,3,0,5,9,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step123980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123981⟩, True.intro⟩, True.intro⟩, step123982⟩, step123983⟩, step123984⟩, True.intro⟩, step123985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123986 : Forces 13 101 11 [1,3,0,5,0,9,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123987 : Forces 13 101 11 [1,3,10,5,0,9,0,0,7,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step197869 : Forces 13 101 12 [1,3,0,5,10,9,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197870 : Forces 13 101 12 [1,3,11,5,10,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step287363 : Forces 13 101 13 [1,3,0,5,10,9,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287364 : Forces 13 101 13 [1,3,12,5,10,9,11,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step287365 : Forces 13 101 13 [1,3,0,5,10,9,11,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step287366 : Forces 13 101 13 [1,3,0,5,10,9,11,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197871 : Forces 13 101 12 [1,3,0,5,10,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step287363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287365⟩, True.intro⟩, step287366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287367 : Forces 13 101 13 [1,3,0,5,10,9,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287368 : Forces 13 101 13 [1,3,12,5,10,9,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step367466 : Forces 13 101 14 [1,3,0,5,10,9,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367467 : Forces 13 101 14 [1,3,13,5,10,9,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step367468 : Forces 13 101 14 [1,3,0,5,10,9,12,11,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step287369 : Forces 13 101 13 [1,3,0,5,10,9,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step367466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287370 : Forces 13 101 13 [1,3,0,5,10,9,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197872 : Forces 13 101 12 [1,3,0,5,10,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step287367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287369⟩, True.intro⟩, True.intro⟩, step287370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197873 : Forces 13 101 12 [1,3,0,5,10,9,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step123988 : Forces 13 101 11 [1,3,0,5,10,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step197869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197871⟩, step197872⟩, True.intro⟩, step197873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197874 : Forces 13 101 12 [1,3,0,5,0,9,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step197875 : Forces 13 101 12 [1,3,11,5,0,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step287371 : Forces 13 101 13 [1,3,0,5,11,9,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287372 : Forces 13 101 13 [1,3,12,5,11,9,10,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step287373 : Forces 13 101 13 [1,3,0,5,11,9,10,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step287374 : Forces 13 101 13 [1,3,0,5,11,9,10,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197876 : Forces 13 101 12 [1,3,0,5,11,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step287371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287373⟩, True.intro⟩, step287374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287375 : Forces 13 101 13 [1,3,0,5,0,9,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287376 : Forces 13 101 13 [1,3,12,5,0,9,10,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step287377 : Forces 13 101 13 [1,3,0,5,12,9,10,11,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step287378 : Forces 13 101 13 [1,3,0,5,0,9,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197877 : Forces 13 101 12 [1,3,0,5,0,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step287375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287376⟩, True.intro⟩, step287377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197878 : Forces 13 101 12 [1,3,0,5,0,9,10,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step123989 : Forces 13 101 11 [1,3,0,5,0,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step197874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197875⟩, True.intro⟩, step197876⟩, True.intro⟩, True.intro⟩, step197877⟩, True.intro⟩, step197878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197879 : Forces 13 101 12 [1,3,0,5,0,9,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287379 : Forces 13 101 13 [1,3,11,5,0,9,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step287380 : Forces 13 101 13 [1,3,11,5,12,9,0,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step367469 : Forces 13 101 14 [1,3,11,5,0,9,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step367470 : Forces 13 101 14 [1,3,11,5,13,9,12,10,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step367471 : Forces 13 101 14 [1,3,11,5,0,9,12,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step287381 : Forces 13 101 13 [1,3,11,5,0,9,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step367469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287382 : Forces 13 101 13 [1,3,11,5,0,9,0,10,7,12,6,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step197880 : Forces 13 101 12 [1,3,11,5,0,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step287379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287380⟩, True.intro⟩, step287381⟩, True.intro⟩, True.intro⟩, step287382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287383 : Forces 13 101 13 [1,3,0,5,11,9,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287384 : Forces 13 101 13 [1,3,12,5,11,9,0,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step367472 : Forces 13 101 14 [1,3,0,5,11,9,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367473 : Forces 13 101 14 [1,3,13,5,11,9,12,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367474 : Forces 13 101 14 [1,3,0,5,11,9,12,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step287385 : Forces 13 101 13 [1,3,0,5,11,9,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step367472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287386 : Forces 13 101 13 [1,3,0,5,11,9,0,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197881 : Forces 13 101 12 [1,3,0,5,11,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step287383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287385⟩, True.intro⟩, True.intro⟩, step287386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287387 : Forces 13 101 13 [1,3,0,5,0,9,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287388 : Forces 13 101 13 [1,3,12,5,0,9,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step287389 : Forces 13 101 13 [1,3,0,5,12,9,11,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step287390 : Forces 13 101 13 [1,3,0,5,0,9,11,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197882 : Forces 13 101 12 [1,3,0,5,0,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step287387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287388⟩, True.intro⟩, step287389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197883 : Forces 13 101 12 [1,3,0,5,0,9,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123990 : Forces 13 101 11 [1,3,0,5,0,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step197879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197880⟩, True.intro⟩, step197881⟩, True.intro⟩, step197882⟩, True.intro⟩, True.intro⟩, step197883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197884 : Forces 13 101 12 [1,3,0,5,0,9,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197885 : Forces 13 101 12 [1,3,11,5,0,9,0,0,7,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197886 : Forces 13 101 12 [1,3,0,5,11,9,0,0,7,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step287391 : Forces 13 101 13 [1,3,0,5,0,9,11,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287392 : Forces 13 101 13 [1,3,12,5,0,9,11,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step287393 : Forces 13 101 13 [1,3,0,5,12,9,11,0,7,10,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step287394 : Forces 13 101 13 [1,3,0,5,0,9,11,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197887 : Forces 13 101 12 [1,3,0,5,0,9,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step287391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287392⟩, True.intro⟩, step287393⟩, True.intro⟩, True.intro⟩, step287394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197888 : Forces 13 101 12 [1,3,0,5,0,9,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123991 : Forces 13 101 11 [1,3,0,5,0,9,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step197884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197885⟩, True.intro⟩, step197886⟩, True.intro⟩, step197887⟩, step197888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67774 : Forces 13 101 10 [1,3,0,5,0,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step123986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123987⟩, True.intro⟩, step123988⟩, True.intro⟩, step123989⟩, step123990⟩, True.intro⟩, step123991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123992 : Forces 13 101 11 [1,3,0,5,0,0,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123993 : Forces 13 101 11 [1,3,10,5,0,0,9,0,7,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1931492a4a0e44f18a40a51852882942),(1250,p 0x2e52924c841c7962948),(417,p 0x52944c841c6962948)] ?_
  decide +kernel

theorem step197889 : Forces 13 101 12 [1,3,0,5,10,0,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197890 : Forces 13 101 12 [1,3,11,5,10,0,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step287395 : Forces 13 101 13 [1,3,0,5,10,11,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287396 : Forces 13 101 13 [1,3,12,5,10,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step287397 : Forces 13 101 13 [1,3,0,5,10,11,9,12,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step287398 : Forces 13 101 13 [1,3,0,5,10,11,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197891 : Forces 13 101 12 [1,3,0,5,10,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step287395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287397⟩, True.intro⟩, step287398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287399 : Forces 13 101 13 [1,3,0,5,10,0,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287400 : Forces 13 101 13 [1,3,12,5,10,0,9,11,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step287401 : Forces 13 101 13 [1,3,0,5,10,12,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287402 : Forces 13 101 13 [1,3,0,5,10,0,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step197892 : Forces 13 101 12 [1,3,0,5,10,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step287399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287400⟩, True.intro⟩, True.intro⟩, step287401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287403 : Forces 13 101 13 [1,3,0,5,10,0,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287404 : Forces 13 101 13 [1,3,12,5,10,0,9,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step367475 : Forces 13 101 14 [1,3,0,5,10,12,9,0,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step367476 : Forces 13 101 14 [1,3,13,5,10,12,9,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367477 : Forces 13 101 14 [1,3,0,5,10,12,9,13,7,11,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step287405 : Forces 13 101 13 [1,3,0,5,10,12,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step367475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287406 : Forces 13 101 13 [1,3,0,5,10,0,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step197893 : Forces 13 101 12 [1,3,0,5,10,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step287403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287404⟩, True.intro⟩, True.intro⟩, step287405⟩, True.intro⟩, step287406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123994 : Forces 13 101 11 [1,3,0,5,10,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step197889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197890⟩, True.intro⟩, True.intro⟩, step197891⟩, True.intro⟩, step197892⟩, True.intro⟩, step197893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197894 : Forces 13 101 12 [1,3,0,5,0,10,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step197895 : Forces 13 101 12 [1,3,11,5,0,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step287407 : Forces 13 101 13 [1,3,0,5,11,10,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step287408 : Forces 13 101 13 [1,3,12,5,11,10,9,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step287409 : Forces 13 101 13 [1,3,0,5,11,10,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step287410 : Forces 13 101 13 [1,3,0,5,11,10,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step197896 : Forces 13 101 12 [1,3,0,5,11,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step287407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287409⟩, True.intro⟩, step287410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287411 : Forces 13 101 13 [1,3,0,5,0,10,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287412 : Forces 13 101 13 [1,3,12,5,0,10,9,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step287413 : Forces 13 101 13 [1,3,0,5,12,10,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287414 : Forces 13 101 13 [1,3,0,5,0,10,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step197897 : Forces 13 101 12 [1,3,0,5,0,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step287411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287412⟩, True.intro⟩, step287413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197898 : Forces 13 101 12 [1,3,0,5,0,10,9,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step123995 : Forces 13 101 11 [1,3,0,5,0,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step197894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197895⟩, True.intro⟩, step197896⟩, True.intro⟩, True.intro⟩, step197897⟩, True.intro⟩, step197898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197899 : Forces 13 101 12 [1,3,0,5,0,0,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197900 : Forces 13 101 12 [1,3,11,5,0,0,9,10,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step287415 : Forces 13 101 13 [1,3,0,5,11,0,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287416 : Forces 13 101 13 [1,3,12,5,11,0,9,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step367478 : Forces 13 101 14 [1,3,0,5,11,12,9,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367479 : Forces 13 101 14 [1,3,13,5,11,12,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367480 : Forces 13 101 14 [1,3,0,5,11,12,9,10,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step287417 : Forces 13 101 13 [1,3,0,5,11,12,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step367478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287418 : Forces 13 101 13 [1,3,0,5,11,0,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step197901 : Forces 13 101 12 [1,3,0,5,11,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step287415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287416⟩, True.intro⟩, True.intro⟩, step287417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287419 : Forces 13 101 13 [1,3,0,5,0,11,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287420 : Forces 13 101 13 [1,3,12,5,0,11,9,10,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step287421 : Forces 13 101 13 [1,3,0,5,12,11,9,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step287422 : Forces 13 101 13 [1,3,0,5,0,11,9,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197902 : Forces 13 101 12 [1,3,0,5,0,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step287419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287420⟩, True.intro⟩, step287421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197903 : Forces 13 101 12 [1,3,0,5,0,0,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step123996 : Forces 13 101 11 [1,3,0,5,0,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step197899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197900⟩, True.intro⟩, step197901⟩, step197902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197904 : Forces 13 101 12 [1,3,0,5,0,0,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197905 : Forces 13 101 12 [1,3,11,5,0,0,9,0,7,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197906 : Forces 13 101 12 [1,3,0,5,11,0,9,0,7,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step287423 : Forces 13 101 13 [1,3,0,5,0,11,9,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287424 : Forces 13 101 13 [1,3,12,5,0,11,9,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step287425 : Forces 13 101 13 [1,3,0,5,12,11,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step367481 : Forces 13 101 14 [1,3,0,5,0,11,9,12,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step367482 : Forces 13 101 14 [1,3,13,5,0,11,9,12,7,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367483 : Forces 13 101 14 [1,3,0,5,13,11,9,12,7,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step287426 : Forces 13 101 13 [1,3,0,5,0,11,9,12,7,10,6,2] [] Required := by
  refine splitGap ?_ step367481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367482⟩, True.intro⟩, step367483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197907 : Forces 13 101 12 [1,3,0,5,0,11,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step287423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287424⟩, True.intro⟩, step287425⟩, True.intro⟩, True.intro⟩, step287426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197908 : Forces 13 101 12 [1,3,0,5,0,0,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123997 : Forces 13 101 11 [1,3,0,5,0,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step197904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197905⟩, True.intro⟩, step197906⟩, step197907⟩, True.intro⟩, step197908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67775 : Forces 13 101 10 [1,3,0,5,0,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step123992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123993⟩, True.intro⟩, step123994⟩, step123995⟩, True.intro⟩, step123996⟩, True.intro⟩, step123997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123998 : Forces 13 101 11 [1,3,0,5,0,0,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step123999 : Forces 13 101 11 [1,3,10,5,0,0,0,9,7,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step197909 : Forces 13 101 12 [1,3,0,5,10,0,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197910 : Forces 13 101 12 [1,3,11,5,10,0,0,9,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step287427 : Forces 13 101 13 [1,3,0,5,10,11,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287428 : Forces 13 101 13 [1,3,12,5,10,11,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step287429 : Forces 13 101 13 [1,3,0,5,10,11,12,9,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step367484 : Forces 13 101 14 [1,3,0,5,10,11,0,9,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367485 : Forces 13 101 14 [1,3,13,5,10,11,0,9,7,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step367486 : Forces 13 101 14 [1,3,0,5,10,11,13,9,7,12,6,2] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step287430 : Forces 13 101 13 [1,3,0,5,10,11,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step367484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197911 : Forces 13 101 12 [1,3,0,5,10,11,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step287427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287429⟩, True.intro⟩, True.intro⟩, step287430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287431 : Forces 13 101 13 [1,3,0,5,10,0,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287432 : Forces 13 101 13 [1,3,12,5,10,0,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step287433 : Forces 13 101 13 [1,3,0,5,10,12,11,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287434 : Forces 13 101 13 [1,3,0,5,10,0,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step197912 : Forces 13 101 12 [1,3,0,5,10,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step287431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287432⟩, True.intro⟩, True.intro⟩, step287433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287435 : Forces 13 101 13 [1,3,0,5,10,0,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step287436 : Forces 13 101 13 [1,3,12,5,10,0,0,9,7,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287437 : Forces 13 101 13 [1,3,0,5,10,12,0,9,7,11,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step367487 : Forces 13 101 14 [1,3,0,5,10,0,12,9,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step367488 : Forces 13 101 14 [1,3,13,5,10,0,12,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367489 : Forces 13 101 14 [1,3,0,5,10,13,12,9,7,11,6,2] [] Required := by
  refine collision 4 7 7 12 35 ?_
  decide +kernel

theorem step287438 : Forces 13 101 13 [1,3,0,5,10,0,12,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step367487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367488⟩, True.intro⟩, True.intro⟩, step367489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197913 : Forces 13 101 12 [1,3,0,5,10,0,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step287435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287436⟩, True.intro⟩, True.intro⟩, step287437⟩, step287438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124000 : Forces 13 101 11 [1,3,0,5,10,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step197909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197910⟩, True.intro⟩, True.intro⟩, step197911⟩, step197912⟩, True.intro⟩, True.intro⟩, step197913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197914 : Forces 13 101 12 [1,3,0,5,0,10,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197915 : Forces 13 101 12 [1,3,11,5,0,10,0,9,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step197916 : Forces 13 101 12 [1,3,0,5,11,10,0,9,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step287439 : Forces 13 101 13 [1,3,0,5,0,10,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287440 : Forces 13 101 13 [1,3,12,5,0,10,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step287441 : Forces 13 101 13 [1,3,0,5,12,10,11,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287442 : Forces 13 101 13 [1,3,0,5,0,10,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step197917 : Forces 13 101 12 [1,3,0,5,0,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step287439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287440⟩, True.intro⟩, step287441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287443 : Forces 13 101 13 [1,3,0,5,0,10,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287444 : Forces 13 101 13 [1,3,12,5,0,10,0,9,7,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287445 : Forces 13 101 13 [1,3,0,5,12,10,0,9,7,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step367490 : Forces 13 101 14 [1,3,0,5,0,10,12,9,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step367491 : Forces 13 101 14 [1,3,13,5,0,10,12,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367492 : Forces 13 101 14 [1,3,0,5,13,10,12,9,7,11,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step287446 : Forces 13 101 13 [1,3,0,5,0,10,12,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step367490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367491⟩, True.intro⟩, step367492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197918 : Forces 13 101 12 [1,3,0,5,0,10,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step287443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287444⟩, True.intro⟩, step287445⟩, True.intro⟩, step287446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124001 : Forces 13 101 11 [1,3,0,5,0,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step197914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197915⟩, True.intro⟩, step197916⟩, True.intro⟩, step197917⟩, True.intro⟩, True.intro⟩, step197918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197919 : Forces 13 101 12 [1,3,0,5,0,0,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197920 : Forces 13 101 12 [1,3,11,5,0,0,10,9,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step197921 : Forces 13 101 12 [1,3,0,5,11,0,10,9,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step287447 : Forces 13 101 13 [1,3,0,5,0,11,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287448 : Forces 13 101 13 [1,3,12,5,0,11,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step367493 : Forces 13 101 14 [1,3,0,5,12,11,10,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367494 : Forces 13 101 14 [1,3,13,5,12,11,10,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367495 : Forces 13 101 14 [1,3,0,5,12,11,10,9,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step287449 : Forces 13 101 13 [1,3,0,5,12,11,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step367493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287450 : Forces 13 101 13 [1,3,0,5,0,11,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step197922 : Forces 13 101 12 [1,3,0,5,0,11,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step287447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287448⟩, True.intro⟩, step287449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197923 : Forces 13 101 12 [1,3,0,5,0,0,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step124002 : Forces 13 101 11 [1,3,0,5,0,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step197919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197920⟩, True.intro⟩, step197921⟩, step197922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124003 : Forces 13 101 11 [1,3,0,5,0,0,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step67776 : Forces 13 101 10 [1,3,0,5,0,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step123998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123999⟩, True.intro⟩, step124000⟩, step124001⟩, step124002⟩, True.intro⟩, True.intro⟩, step124003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124004 : Forces 13 101 11 [1,3,0,5,0,0,0,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step124005 : Forces 13 101 11 [1,3,10,5,0,0,0,0,7,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step124006 : Forces 13 101 11 [1,3,0,5,10,0,0,0,7,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step197924 : Forces 13 101 12 [1,3,0,5,0,10,0,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197925 : Forces 13 101 12 [1,3,11,5,0,10,0,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step197926 : Forces 13 101 12 [1,3,0,5,11,10,0,0,7,9,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step287451 : Forces 13 101 13 [1,3,0,5,0,10,11,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287452 : Forces 13 101 13 [1,3,12,5,0,10,11,0,7,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287453 : Forces 13 101 13 [1,3,0,5,12,10,11,0,7,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step367496 : Forces 13 101 14 [1,3,0,5,0,10,11,12,7,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step367497 : Forces 13 101 14 [1,3,13,5,0,10,11,12,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367498 : Forces 13 101 14 [1,3,0,5,13,10,11,12,7,9,6,2] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step287454 : Forces 13 101 13 [1,3,0,5,0,10,11,12,7,9,6,2] [] Required := by
  refine splitGap ?_ step367496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367497⟩, True.intro⟩, step367498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197927 : Forces 13 101 12 [1,3,0,5,0,10,11,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step287451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287452⟩, True.intro⟩, step287453⟩, True.intro⟩, True.intro⟩, step287454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287455 : Forces 13 101 13 [1,3,0,5,0,10,0,11,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287456 : Forces 13 101 13 [1,3,12,5,0,10,0,11,7,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287457 : Forces 13 101 13 [1,3,0,5,12,10,0,11,7,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step287458 : Forces 13 101 13 [1,3,0,5,0,10,12,11,7,9,6,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step197928 : Forces 13 101 12 [1,3,0,5,0,10,0,11,7,9,6,2] [] Required := by
  refine splitGap ?_ step287455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287456⟩, True.intro⟩, step287457⟩, True.intro⟩, step287458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124007 : Forces 13 101 11 [1,3,0,5,0,10,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step197924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197925⟩, True.intro⟩, step197926⟩, True.intro⟩, step197927⟩, step197928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197929 : Forces 13 101 12 [1,3,0,5,0,0,10,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197930 : Forces 13 101 12 [1,3,11,5,0,0,10,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step197931 : Forces 13 101 12 [1,3,0,5,11,0,10,0,7,9,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step287459 : Forces 13 101 13 [1,3,0,5,0,11,10,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287460 : Forces 13 101 13 [1,3,12,5,0,11,10,0,7,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287461 : Forces 13 101 13 [1,3,0,5,12,11,10,0,7,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step287462 : Forces 13 101 13 [1,3,0,5,0,11,10,12,7,9,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step197932 : Forces 13 101 12 [1,3,0,5,0,11,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step287459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287460⟩, True.intro⟩, step287461⟩, True.intro⟩, True.intro⟩, step287462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287463 : Forces 13 101 13 [1,3,0,5,0,0,10,11,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step287464 : Forces 13 101 13 [1,3,12,5,0,0,10,11,7,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287465 : Forces 13 101 13 [1,3,0,5,12,0,10,11,7,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step287466 : Forces 13 101 13 [1,3,0,5,0,12,10,11,7,9,6,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step197933 : Forces 13 101 12 [1,3,0,5,0,0,10,11,7,9,6,2] [] Required := by
  refine splitGap ?_ step287463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287464⟩, True.intro⟩, step287465⟩, step287466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124008 : Forces 13 101 11 [1,3,0,5,0,0,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step197929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197930⟩, True.intro⟩, step197931⟩, step197932⟩, True.intro⟩, step197933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124009 : Forces 13 101 11 [1,3,0,5,0,0,0,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step67777 : Forces 13 101 10 [1,3,0,5,0,0,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step124004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124005⟩, True.intro⟩, step124006⟩, step124007⟩, step124008⟩, step124009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31909 : Forces 13 101 9 [1,3,0,5,0,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67772⟩, True.intro⟩, step67773⟩, step67774⟩, step67775⟩, step67776⟩, True.intro⟩, step67777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14385 : Forces 13 101 8 [1,3,0,5,0,0,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step31909
  decide +kernel

end Pure13L101

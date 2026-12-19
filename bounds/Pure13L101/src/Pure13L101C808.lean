import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step67778 : Forces 13 101 10 [1,3,0,5,0,0,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step67779 : Forces 13 101 10 [1,3,9,5,0,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step124010 : Forces 13 101 11 [1,3,0,5,9,0,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step124011 : Forces 13 101 11 [1,3,10,5,9,0,0,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step197934 : Forces 13 101 12 [1,3,0,5,9,10,0,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step197935 : Forces 13 101 12 [1,3,11,5,9,10,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287467 : Forces 13 101 13 [1,3,0,5,9,10,11,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step287468 : Forces 13 101 13 [1,3,12,5,9,10,11,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445843 : Forces 13 101 17 [1,3,0,5,9,10,11,12,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445844 : Forces 13 101 17 [1,3,16,5,9,10,11,12,0,7,6,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step445845 : Forces 13 101 17 [1,3,0,5,9,10,11,12,16,7,6,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step436173 : Forces 13 101 16 [1,3,0,5,9,10,11,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step445843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413330 : Forces 13 101 15 [1,3,0,5,9,10,11,12,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436173
  decide +kernel

theorem step367499 : Forces 13 101 14 [1,3,0,5,9,10,11,12,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step413330
  decide +kernel

theorem step287469 : Forces 13 101 13 [1,3,0,5,9,10,11,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367499
  decide +kernel

theorem step287470 : Forces 13 101 13 [1,3,0,5,9,10,11,0,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step197936 : Forces 13 101 12 [1,3,0,5,9,10,11,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step287467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287469⟩, step287470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287471 : Forces 13 101 13 [1,3,0,5,9,10,0,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step287472 : Forces 13 101 13 [1,3,12,5,9,10,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445846 : Forces 13 101 17 [1,3,0,5,9,10,12,11,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445847 : Forces 13 101 17 [1,3,16,5,9,10,12,11,0,7,6,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step445848 : Forces 13 101 17 [1,3,0,5,9,10,12,11,16,7,6,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step436174 : Forces 13 101 16 [1,3,0,5,9,10,12,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step445846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413331 : Forces 13 101 15 [1,3,0,5,9,10,12,11,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436174
  decide +kernel

theorem step367500 : Forces 13 101 14 [1,3,0,5,9,10,12,11,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step413331
  decide +kernel

theorem step287473 : Forces 13 101 13 [1,3,0,5,9,10,12,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367500
  decide +kernel

theorem step287474 : Forces 13 101 13 [1,3,0,5,9,10,0,11,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step197937 : Forces 13 101 12 [1,3,0,5,9,10,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step287471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287473⟩, True.intro⟩, step287474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197938 : Forces 13 101 12 [1,3,0,5,9,10,0,0,11,7,6,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step124012 : Forces 13 101 11 [1,3,0,5,9,10,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step197934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197936⟩, step197937⟩, step197938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197939 : Forces 13 101 12 [1,3,0,5,9,0,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197940 : Forces 13 101 12 [1,3,11,5,9,0,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287475 : Forces 13 101 13 [1,3,0,5,9,11,10,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step287476 : Forces 13 101 13 [1,3,12,5,9,11,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445849 : Forces 13 101 17 [1,3,0,5,9,11,10,12,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445850 : Forces 13 101 17 [1,3,16,5,9,11,10,12,0,7,6,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step445851 : Forces 13 101 17 [1,3,0,5,9,11,10,12,16,7,6,2] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step436175 : Forces 13 101 16 [1,3,0,5,9,11,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step445849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413332 : Forces 13 101 15 [1,3,0,5,9,11,10,12,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436175
  decide +kernel

theorem step367501 : Forces 13 101 14 [1,3,0,5,9,11,10,12,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step413332
  decide +kernel

theorem step287477 : Forces 13 101 13 [1,3,0,5,9,11,10,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367501
  decide +kernel

theorem step287478 : Forces 13 101 13 [1,3,0,5,9,11,10,0,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step197941 : Forces 13 101 12 [1,3,0,5,9,11,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step287475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287477⟩, step287478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287479 : Forces 13 101 13 [1,3,0,5,9,0,10,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287480 : Forces 13 101 13 [1,3,12,5,9,0,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287481 : Forces 13 101 13 [1,3,0,5,9,12,10,11,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step445852 : Forces 13 101 17 [1,3,0,5,9,0,10,11,12,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445853 : Forces 13 101 17 [1,3,16,5,9,0,10,11,12,7,6,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step445854 : Forces 13 101 17 [1,3,0,5,9,16,10,11,12,7,6,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step436176 : Forces 13 101 16 [1,3,0,5,9,0,10,11,12,7,6,2] [] Required := by
  refine splitGap ?_ step445852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445853⟩, True.intro⟩, True.intro⟩, step445854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413333 : Forces 13 101 15 [1,3,0,5,9,0,10,11,12,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436176
  decide +kernel

theorem step367502 : Forces 13 101 14 [1,3,0,5,9,0,10,11,12,7,6,2] [] Required := by
  refine advance 3 5 ?_ step413333
  decide +kernel

theorem step287482 : Forces 13 101 13 [1,3,0,5,9,0,10,11,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367502
  decide +kernel

theorem step197942 : Forces 13 101 12 [1,3,0,5,9,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step287479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287480⟩, True.intro⟩, True.intro⟩, step287481⟩, True.intro⟩, True.intro⟩, step287482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287483 : Forces 13 101 13 [1,3,0,5,9,0,10,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287484 : Forces 13 101 13 [1,3,12,5,9,0,10,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287485 : Forces 13 101 13 [1,3,0,5,9,12,10,0,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step287486 : Forces 13 101 13 [1,3,0,5,9,0,10,12,11,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step197943 : Forces 13 101 12 [1,3,0,5,9,0,10,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step287483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287484⟩, True.intro⟩, True.intro⟩, step287485⟩, True.intro⟩, step287486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124013 : Forces 13 101 11 [1,3,0,5,9,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step197939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197940⟩, True.intro⟩, True.intro⟩, step197941⟩, True.intro⟩, step197942⟩, step197943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197944 : Forces 13 101 12 [1,3,0,5,9,0,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step197945 : Forces 13 101 12 [1,3,11,5,9,0,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287487 : Forces 13 101 13 [1,3,0,5,9,11,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step287488 : Forces 13 101 13 [1,3,12,5,9,11,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445855 : Forces 13 101 17 [1,3,0,5,9,11,12,10,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445856 : Forces 13 101 17 [1,3,16,5,9,11,12,10,0,7,6,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step445857 : Forces 13 101 17 [1,3,0,5,9,11,12,10,16,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step436177 : Forces 13 101 16 [1,3,0,5,9,11,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step445855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413334 : Forces 13 101 15 [1,3,0,5,9,11,12,10,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436177
  decide +kernel

theorem step367503 : Forces 13 101 14 [1,3,0,5,9,11,12,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step413334
  decide +kernel

theorem step287489 : Forces 13 101 13 [1,3,0,5,9,11,12,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367503
  decide +kernel

theorem step287490 : Forces 13 101 13 [1,3,0,5,9,11,0,10,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step197946 : Forces 13 101 12 [1,3,0,5,9,11,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step287487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287489⟩, True.intro⟩, step287490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287491 : Forces 13 101 13 [1,3,0,5,9,0,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287492 : Forces 13 101 13 [1,3,12,5,9,0,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287493 : Forces 13 101 13 [1,3,0,5,9,12,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step287494 : Forces 13 101 13 [1,3,0,5,9,0,11,10,12,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step197947 : Forces 13 101 12 [1,3,0,5,9,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step287491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287492⟩, True.intro⟩, True.intro⟩, step287493⟩, True.intro⟩, True.intro⟩, step287494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197948 : Forces 13 101 12 [1,3,0,5,9,0,0,10,11,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step124014 : Forces 13 101 11 [1,3,0,5,9,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step197944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197945⟩, True.intro⟩, True.intro⟩, step197946⟩, step197947⟩, True.intro⟩, step197948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124015 : Forces 13 101 11 [1,3,0,5,9,0,0,0,10,7,6,2] [] Required := by
  refine priced 10001 [(667,p 0x65344731439882c518828c2),(666,p 0x4d13c6314318824418820c2),(2667,p 0x89e318c)] ?_
  decide +kernel

theorem step67780 : Forces 13 101 10 [1,3,0,5,9,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step124010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124011⟩, True.intro⟩, True.intro⟩, step124012⟩, step124013⟩, step124014⟩, step124015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124016 : Forces 13 101 11 [1,3,0,5,0,9,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step124017 : Forces 13 101 11 [1,3,10,5,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step124018 : Forces 13 101 11 [1,3,0,5,10,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step197949 : Forces 13 101 12 [1,3,0,5,0,9,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step197950 : Forces 13 101 12 [1,3,11,5,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287495 : Forces 13 101 13 [1,3,0,5,11,9,10,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step287496 : Forces 13 101 13 [1,3,12,5,11,9,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413335 : Forces 13 101 15 [1,3,0,5,11,9,10,12,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413336 : Forces 13 101 15 [1,3,14,5,11,9,10,12,0,7,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step449609 : Forces 13 101 18 [1,3,0,5,11,9,10,12,14,7,6,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449610 : Forces 13 101 18 [1,3,17,5,11,9,10,12,14,7,6,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step445858 : Forces 13 101 17 [1,3,0,5,11,9,10,12,14,7,6,2] [] Required := by
  refine splitGap ?_ step449609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436178 : Forces 13 101 16 [1,3,0,5,11,9,10,12,14,7,6,2] [] Required := by
  refine advance 3 5 ?_ step445858
  decide +kernel

theorem step413337 : Forces 13 101 15 [1,3,0,5,11,9,10,12,14,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436178
  decide +kernel

theorem step367504 : Forces 13 101 14 [1,3,0,5,11,9,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step413335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287497 : Forces 13 101 13 [1,3,0,5,11,9,10,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367504
  decide +kernel

theorem step287498 : Forces 13 101 13 [1,3,0,5,11,9,10,0,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step197951 : Forces 13 101 12 [1,3,0,5,11,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step287495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287497⟩, step287498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287499 : Forces 13 101 13 [1,3,0,5,0,9,10,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step287500 : Forces 13 101 13 [1,3,12,5,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287501 : Forces 13 101 13 [1,3,0,5,12,9,10,11,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step287502 : Forces 13 101 13 [1,3,0,5,0,9,10,11,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step197952 : Forces 13 101 12 [1,3,0,5,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step287499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287500⟩, True.intro⟩, step287501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287503 : Forces 13 101 13 [1,3,0,5,0,9,10,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287504 : Forces 13 101 13 [1,3,12,5,0,9,10,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287505 : Forces 13 101 13 [1,3,0,5,12,9,10,0,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step413338 : Forces 13 101 15 [1,3,0,5,0,9,10,12,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413339 : Forces 13 101 15 [1,3,14,5,0,9,10,12,11,7,6,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step413340 : Forces 13 101 15 [1,3,0,5,14,9,10,12,11,7,6,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step367505 : Forces 13 101 14 [1,3,0,5,0,9,10,12,11,7,6,2] [] Required := by
  refine splitGap ?_ step413338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413339⟩, True.intro⟩, step413340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287506 : Forces 13 101 13 [1,3,0,5,0,9,10,12,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367505
  decide +kernel

theorem step197953 : Forces 13 101 12 [1,3,0,5,0,9,10,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step287503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287504⟩, True.intro⟩, step287505⟩, True.intro⟩, True.intro⟩, step287506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124019 : Forces 13 101 11 [1,3,0,5,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step197949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197950⟩, True.intro⟩, step197951⟩, True.intro⟩, True.intro⟩, step197952⟩, step197953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197954 : Forces 13 101 12 [1,3,0,5,0,9,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197955 : Forces 13 101 12 [1,3,11,5,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287507 : Forces 13 101 13 [1,3,0,5,11,9,0,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step287508 : Forces 13 101 13 [1,3,12,5,11,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413341 : Forces 13 101 15 [1,3,0,5,11,9,12,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413342 : Forces 13 101 15 [1,3,14,5,11,9,12,10,0,7,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step413343 : Forces 13 101 15 [1,3,0,5,11,9,12,10,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step367506 : Forces 13 101 14 [1,3,0,5,11,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step413341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287509 : Forces 13 101 13 [1,3,0,5,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367506
  decide +kernel

theorem step287510 : Forces 13 101 13 [1,3,0,5,11,9,0,10,12,7,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step197956 : Forces 13 101 12 [1,3,0,5,11,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step287507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287509⟩, True.intro⟩, step287510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287511 : Forces 13 101 13 [1,3,0,5,0,9,11,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step287512 : Forces 13 101 13 [1,3,12,5,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287513 : Forces 13 101 13 [1,3,0,5,12,9,11,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step413344 : Forces 13 101 15 [1,3,0,5,0,9,11,10,12,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413345 : Forces 13 101 15 [1,3,14,5,0,9,11,10,12,7,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step413346 : Forces 13 101 15 [1,3,0,5,14,9,11,10,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step367507 : Forces 13 101 14 [1,3,0,5,0,9,11,10,12,7,6,2] [] Required := by
  refine splitGap ?_ step413344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413345⟩, True.intro⟩, step413346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287514 : Forces 13 101 13 [1,3,0,5,0,9,11,10,12,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367507
  decide +kernel

theorem step197957 : Forces 13 101 12 [1,3,0,5,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step287511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287512⟩, True.intro⟩, step287513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287515 : Forces 13 101 13 [1,3,0,5,0,9,0,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287516 : Forces 13 101 13 [1,3,12,5,0,9,0,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287517 : Forces 13 101 13 [1,3,0,5,12,9,0,10,11,7,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step287518 : Forces 13 101 13 [1,3,0,5,0,9,12,10,11,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step197958 : Forces 13 101 12 [1,3,0,5,0,9,0,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step287515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287516⟩, True.intro⟩, step287517⟩, True.intro⟩, step287518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124020 : Forces 13 101 11 [1,3,0,5,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step197954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197955⟩, True.intro⟩, step197956⟩, True.intro⟩, step197957⟩, True.intro⟩, step197958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197959 : Forces 13 101 12 [1,3,0,5,0,9,0,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197960 : Forces 13 101 12 [1,3,11,5,0,9,0,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step197961 : Forces 13 101 12 [1,3,0,5,11,9,0,0,10,7,6,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step287519 : Forces 13 101 13 [1,3,0,5,0,9,11,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287520 : Forces 13 101 13 [1,3,12,5,0,9,11,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287521 : Forces 13 101 13 [1,3,0,5,12,9,11,0,10,7,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step287522 : Forces 13 101 13 [1,3,0,5,0,9,11,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197962 : Forces 13 101 12 [1,3,0,5,0,9,11,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step287519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287520⟩, True.intro⟩, step287521⟩, True.intro⟩, True.intro⟩, step287522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287523 : Forces 13 101 13 [1,3,0,5,0,9,0,11,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287524 : Forces 13 101 13 [1,3,12,5,0,9,0,11,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287525 : Forces 13 101 13 [1,3,0,5,12,9,0,11,10,7,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step287526 : Forces 13 101 13 [1,3,0,5,0,9,12,11,10,7,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197963 : Forces 13 101 12 [1,3,0,5,0,9,0,11,10,7,6,2] [] Required := by
  refine splitGap ?_ step287523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287524⟩, True.intro⟩, step287525⟩, True.intro⟩, step287526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124021 : Forces 13 101 11 [1,3,0,5,0,9,0,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step197959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197960⟩, True.intro⟩, step197961⟩, True.intro⟩, step197962⟩, step197963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67781 : Forces 13 101 10 [1,3,0,5,0,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step124016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124017⟩, True.intro⟩, step124018⟩, True.intro⟩, step124019⟩, step124020⟩, step124021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124022 : Forces 13 101 11 [1,3,0,5,0,0,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step124023 : Forces 13 101 11 [1,3,10,5,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step124024 : Forces 13 101 11 [1,3,0,5,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step197964 : Forces 13 101 12 [1,3,0,5,0,10,9,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step197965 : Forces 13 101 12 [1,3,11,5,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287527 : Forces 13 101 13 [1,3,0,5,11,10,9,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step287528 : Forces 13 101 13 [1,3,12,5,11,10,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287529 : Forces 13 101 13 [1,3,0,5,11,10,9,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step287530 : Forces 13 101 13 [1,3,0,5,11,10,9,0,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step197966 : Forces 13 101 12 [1,3,0,5,11,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step287527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287529⟩, step287530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287531 : Forces 13 101 13 [1,3,0,5,0,10,9,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step287532 : Forces 13 101 13 [1,3,12,5,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413347 : Forces 13 101 15 [1,3,0,5,12,10,9,11,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413348 : Forces 13 101 15 [1,3,14,5,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step413349 : Forces 13 101 15 [1,3,0,5,12,10,9,11,14,7,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step367508 : Forces 13 101 14 [1,3,0,5,12,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step413347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287533 : Forces 13 101 13 [1,3,0,5,12,10,9,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367508
  decide +kernel

theorem step287534 : Forces 13 101 13 [1,3,0,5,0,10,9,11,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step197967 : Forces 13 101 12 [1,3,0,5,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step287531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287532⟩, True.intro⟩, step287533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287535 : Forces 13 101 13 [1,3,0,5,0,10,9,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287536 : Forces 13 101 13 [1,3,12,5,0,10,9,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413350 : Forces 13 101 15 [1,3,0,5,12,10,9,0,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413351 : Forces 13 101 15 [1,3,14,5,12,10,9,0,11,7,6,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step445859 : Forces 13 101 17 [1,3,0,5,12,10,9,14,11,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445860 : Forces 13 101 17 [1,3,16,5,12,10,9,14,11,7,6,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step436179 : Forces 13 101 16 [1,3,0,5,12,10,9,14,11,7,6,2] [] Required := by
  refine splitGap ?_ step445859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413352 : Forces 13 101 15 [1,3,0,5,12,10,9,14,11,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436179
  decide +kernel

theorem step367509 : Forces 13 101 14 [1,3,0,5,12,10,9,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step413350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287537 : Forces 13 101 13 [1,3,0,5,12,10,9,0,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367509
  decide +kernel

theorem step413353 : Forces 13 101 15 [1,3,0,5,0,10,9,12,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413354 : Forces 13 101 15 [1,3,14,5,0,10,9,12,11,7,6,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step413355 : Forces 13 101 15 [1,3,0,5,14,10,9,12,11,7,6,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step367510 : Forces 13 101 14 [1,3,0,5,0,10,9,12,11,7,6,2] [] Required := by
  refine splitGap ?_ step413353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413354⟩, True.intro⟩, step413355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287538 : Forces 13 101 13 [1,3,0,5,0,10,9,12,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367510
  decide +kernel

theorem step197968 : Forces 13 101 12 [1,3,0,5,0,10,9,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step287535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287536⟩, True.intro⟩, step287537⟩, True.intro⟩, True.intro⟩, step287538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124025 : Forces 13 101 11 [1,3,0,5,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step197964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197965⟩, True.intro⟩, step197966⟩, True.intro⟩, True.intro⟩, step197967⟩, step197968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197969 : Forces 13 101 12 [1,3,0,5,0,0,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step197970 : Forces 13 101 12 [1,3,11,5,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287539 : Forces 13 101 13 [1,3,0,5,11,0,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287540 : Forces 13 101 13 [1,3,12,5,11,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413356 : Forces 13 101 15 [1,3,0,5,11,12,9,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413357 : Forces 13 101 15 [1,3,14,5,11,12,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step413358 : Forces 13 101 15 [1,3,0,5,11,12,9,10,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step367511 : Forces 13 101 14 [1,3,0,5,11,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step413356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287541 : Forces 13 101 13 [1,3,0,5,11,12,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367511
  decide +kernel

theorem step287542 : Forces 13 101 13 [1,3,0,5,11,0,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step197971 : Forces 13 101 12 [1,3,0,5,11,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step287539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287540⟩, True.intro⟩, True.intro⟩, step287541⟩, True.intro⟩, True.intro⟩, step287542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287543 : Forces 13 101 13 [1,3,0,5,0,11,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step287544 : Forces 13 101 13 [1,3,12,5,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413359 : Forces 13 101 15 [1,3,0,5,12,11,9,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413360 : Forces 13 101 15 [1,3,14,5,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step413361 : Forces 13 101 15 [1,3,0,5,12,11,9,10,14,7,6,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step367512 : Forces 13 101 14 [1,3,0,5,12,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step413359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287545 : Forces 13 101 13 [1,3,0,5,12,11,9,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367512
  decide +kernel

theorem step287546 : Forces 13 101 13 [1,3,0,5,0,11,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step197972 : Forces 13 101 12 [1,3,0,5,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step287543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287544⟩, True.intro⟩, step287545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287547 : Forces 13 101 13 [1,3,0,5,0,0,9,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step287548 : Forces 13 101 13 [1,3,12,5,0,0,9,10,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413362 : Forces 13 101 15 [1,3,0,5,12,0,9,10,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413363 : Forces 13 101 15 [1,3,14,5,12,0,9,10,11,7,6,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step413364 : Forces 13 101 15 [1,3,0,5,12,14,9,10,11,7,6,2] [] Required := by
  refine collision 4 6 8 12 26 ?_
  decide +kernel

theorem step367513 : Forces 13 101 14 [1,3,0,5,12,0,9,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step413362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413363⟩, True.intro⟩, True.intro⟩, step413364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287549 : Forces 13 101 13 [1,3,0,5,12,0,9,10,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367513
  decide +kernel

theorem step287550 : Forces 13 101 13 [1,3,0,5,0,12,9,10,11,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step197973 : Forces 13 101 12 [1,3,0,5,0,0,9,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step287547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287548⟩, True.intro⟩, step287549⟩, step287550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124026 : Forces 13 101 11 [1,3,0,5,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step197969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197970⟩, True.intro⟩, step197971⟩, step197972⟩, True.intro⟩, True.intro⟩, step197973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197974 : Forces 13 101 12 [1,3,0,5,0,0,9,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197975 : Forces 13 101 12 [1,3,11,5,0,0,9,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287551 : Forces 13 101 13 [1,3,0,5,11,0,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step287552 : Forces 13 101 13 [1,3,12,5,11,0,9,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287553 : Forces 13 101 13 [1,3,0,5,11,12,9,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step413365 : Forces 13 101 15 [1,3,0,5,11,0,9,12,10,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413366 : Forces 13 101 15 [1,3,14,5,11,0,9,12,10,7,6,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step413367 : Forces 13 101 15 [1,3,0,5,11,14,9,12,10,7,6,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step367514 : Forces 13 101 14 [1,3,0,5,11,0,9,12,10,7,6,2] [] Required := by
  refine splitGap ?_ step413365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413366⟩, True.intro⟩, True.intro⟩, step413367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287554 : Forces 13 101 13 [1,3,0,5,11,0,9,12,10,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367514
  decide +kernel

theorem step197976 : Forces 13 101 12 [1,3,0,5,11,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step287551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287552⟩, True.intro⟩, True.intro⟩, step287553⟩, True.intro⟩, step287554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287555 : Forces 13 101 13 [1,3,0,5,0,11,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287556 : Forces 13 101 13 [1,3,12,5,0,11,9,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287557 : Forces 13 101 13 [1,3,0,5,12,11,9,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step413368 : Forces 13 101 15 [1,3,0,5,0,11,9,12,10,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413369 : Forces 13 101 15 [1,3,14,5,0,11,9,12,10,7,6,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step413370 : Forces 13 101 15 [1,3,0,5,14,11,9,12,10,7,6,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step367515 : Forces 13 101 14 [1,3,0,5,0,11,9,12,10,7,6,2] [] Required := by
  refine splitGap ?_ step413368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413369⟩, True.intro⟩, step413370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287558 : Forces 13 101 13 [1,3,0,5,0,11,9,12,10,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367515
  decide +kernel

theorem step197977 : Forces 13 101 12 [1,3,0,5,0,11,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step287555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287556⟩, True.intro⟩, step287557⟩, True.intro⟩, True.intro⟩, step287558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287559 : Forces 13 101 13 [1,3,0,5,0,0,9,11,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step287560 : Forces 13 101 13 [1,3,12,5,0,0,9,11,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287561 : Forces 13 101 13 [1,3,0,5,12,0,9,11,10,7,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step287562 : Forces 13 101 13 [1,3,0,5,0,12,9,11,10,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step197978 : Forces 13 101 12 [1,3,0,5,0,0,9,11,10,7,6,2] [] Required := by
  refine splitGap ?_ step287559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287560⟩, True.intro⟩, step287561⟩, step287562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124027 : Forces 13 101 11 [1,3,0,5,0,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step197974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197975⟩, True.intro⟩, step197976⟩, step197977⟩, True.intro⟩, step197978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67782 : Forces 13 101 10 [1,3,0,5,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step124022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124023⟩, True.intro⟩, step124024⟩, step124025⟩, True.intro⟩, step124026⟩, step124027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124028 : Forces 13 101 11 [1,3,0,5,0,0,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step124029 : Forces 13 101 11 [1,3,10,5,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step124030 : Forces 13 101 11 [1,3,0,5,10,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step197979 : Forces 13 101 12 [1,3,0,5,0,10,0,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197980 : Forces 13 101 12 [1,3,11,5,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287563 : Forces 13 101 13 [1,3,0,5,11,10,0,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step287564 : Forces 13 101 13 [1,3,12,5,11,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287565 : Forces 13 101 13 [1,3,0,5,11,10,12,9,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step287566 : Forces 13 101 13 [1,3,0,5,11,10,0,9,12,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step197981 : Forces 13 101 12 [1,3,0,5,11,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step287563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287565⟩, True.intro⟩, step287566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287567 : Forces 13 101 13 [1,3,0,5,0,10,11,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step287568 : Forces 13 101 13 [1,3,12,5,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413371 : Forces 13 101 15 [1,3,0,5,12,10,11,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413372 : Forces 13 101 15 [1,3,14,5,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step413373 : Forces 13 101 15 [1,3,0,5,12,10,11,9,14,7,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step367516 : Forces 13 101 14 [1,3,0,5,12,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step413371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287569 : Forces 13 101 13 [1,3,0,5,12,10,11,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367516
  decide +kernel

theorem step287570 : Forces 13 101 13 [1,3,0,5,0,10,11,9,12,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step197982 : Forces 13 101 12 [1,3,0,5,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step287567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287568⟩, True.intro⟩, step287569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287571 : Forces 13 101 13 [1,3,0,5,0,10,0,9,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287572 : Forces 13 101 13 [1,3,12,5,0,10,0,9,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287573 : Forces 13 101 13 [1,3,0,5,12,10,0,9,11,7,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step413374 : Forces 13 101 15 [1,3,0,5,0,10,12,9,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413375 : Forces 13 101 15 [1,3,14,5,0,10,12,9,11,7,6,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step413376 : Forces 13 101 15 [1,3,0,5,14,10,12,9,11,7,6,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step367517 : Forces 13 101 14 [1,3,0,5,0,10,12,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step413374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413375⟩, True.intro⟩, step413376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287574 : Forces 13 101 13 [1,3,0,5,0,10,12,9,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367517
  decide +kernel

theorem step197983 : Forces 13 101 12 [1,3,0,5,0,10,0,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step287571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287572⟩, True.intro⟩, step287573⟩, True.intro⟩, step287574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124031 : Forces 13 101 11 [1,3,0,5,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step197979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197980⟩, True.intro⟩, step197981⟩, True.intro⟩, step197982⟩, True.intro⟩, step197983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197984 : Forces 13 101 12 [1,3,0,5,0,0,10,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step197985 : Forces 13 101 12 [1,3,11,5,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step287575 : Forces 13 101 13 [1,3,0,5,11,0,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287576 : Forces 13 101 13 [1,3,12,5,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413377 : Forces 13 101 15 [1,3,0,5,11,12,10,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413378 : Forces 13 101 15 [1,3,14,5,11,12,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step413379 : Forces 13 101 15 [1,3,0,5,11,12,10,9,14,7,6,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step367518 : Forces 13 101 14 [1,3,0,5,11,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step413377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287577 : Forces 13 101 13 [1,3,0,5,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367518
  decide +kernel

theorem step287578 : Forces 13 101 13 [1,3,0,5,11,0,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step197986 : Forces 13 101 12 [1,3,0,5,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step287575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287576⟩, True.intro⟩, True.intro⟩, step287577⟩, True.intro⟩, True.intro⟩, step287578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287579 : Forces 13 101 13 [1,3,0,5,0,11,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step287580 : Forces 13 101 13 [1,3,12,5,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413380 : Forces 13 101 15 [1,3,0,5,12,11,10,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413381 : Forces 13 101 15 [1,3,14,5,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step413382 : Forces 13 101 15 [1,3,0,5,12,11,10,9,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step367519 : Forces 13 101 14 [1,3,0,5,12,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step413380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287581 : Forces 13 101 13 [1,3,0,5,12,11,10,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367519
  decide +kernel

theorem step287582 : Forces 13 101 13 [1,3,0,5,0,11,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step197987 : Forces 13 101 12 [1,3,0,5,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step287579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287580⟩, True.intro⟩, step287581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287583 : Forces 13 101 13 [1,3,0,5,0,0,10,9,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step287584 : Forces 13 101 13 [1,3,12,5,0,0,10,9,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413383 : Forces 13 101 15 [1,3,0,5,12,0,10,9,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413384 : Forces 13 101 15 [1,3,14,5,12,0,10,9,11,7,6,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step413385 : Forces 13 101 15 [1,3,0,5,12,14,10,9,11,7,6,2] [] Required := by
  refine collision 4 6 8 12 26 ?_
  decide +kernel

theorem step367520 : Forces 13 101 14 [1,3,0,5,12,0,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step413383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413384⟩, True.intro⟩, True.intro⟩, step413385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287585 : Forces 13 101 13 [1,3,0,5,12,0,10,9,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367520
  decide +kernel

theorem step413386 : Forces 13 101 15 [1,3,0,5,0,12,10,9,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413387 : Forces 13 101 15 [1,3,14,5,0,12,10,9,11,7,6,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step413388 : Forces 13 101 15 [1,3,0,5,14,12,10,9,11,7,6,2] [] Required := by
  refine collision 4 6 8 12 26 ?_
  decide +kernel

theorem step367521 : Forces 13 101 14 [1,3,0,5,0,12,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step413386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413387⟩, True.intro⟩, step413388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287586 : Forces 13 101 13 [1,3,0,5,0,12,10,9,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367521
  decide +kernel

theorem step197988 : Forces 13 101 12 [1,3,0,5,0,0,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step287583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287584⟩, True.intro⟩, step287585⟩, step287586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124032 : Forces 13 101 11 [1,3,0,5,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step197984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197985⟩, True.intro⟩, step197986⟩, step197987⟩, True.intro⟩, True.intro⟩, step197988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124033 : Forces 13 101 11 [1,3,0,5,0,0,0,9,10,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step67783 : Forces 13 101 10 [1,3,0,5,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step124028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124029⟩, True.intro⟩, step124030⟩, step124031⟩, step124032⟩, True.intro⟩, step124033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124034 : Forces 13 101 11 [1,3,0,5,0,0,0,0,9,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step124035 : Forces 13 101 11 [1,3,10,5,0,0,0,0,9,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step124036 : Forces 13 101 11 [1,3,0,5,10,0,0,0,9,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step197989 : Forces 13 101 12 [1,3,0,5,0,10,0,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197990 : Forces 13 101 12 [1,3,11,5,0,10,0,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step197991 : Forces 13 101 12 [1,3,0,5,11,10,0,0,9,7,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step287587 : Forces 13 101 13 [1,3,0,5,0,10,11,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287588 : Forces 13 101 13 [1,3,12,5,0,10,11,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step287589 : Forces 13 101 13 [1,3,0,5,12,10,11,0,9,7,6,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step287590 : Forces 13 101 13 [1,3,0,5,0,10,11,12,9,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step197992 : Forces 13 101 12 [1,3,0,5,0,10,11,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step287587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287588⟩, True.intro⟩, step287589⟩, True.intro⟩, True.intro⟩, step287590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197993 : Forces 13 101 12 [1,3,0,5,0,10,0,11,9,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step124037 : Forces 13 101 11 [1,3,0,5,0,10,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step197989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197990⟩, True.intro⟩, step197991⟩, True.intro⟩, step197992⟩, step197993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197994 : Forces 13 101 12 [1,3,0,5,0,0,10,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197995 : Forces 13 101 12 [1,3,11,5,0,0,10,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step197996 : Forces 13 101 12 [1,3,0,5,11,0,10,0,9,7,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step287591 : Forces 13 101 13 [1,3,0,5,0,11,10,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step287592 : Forces 13 101 13 [1,3,12,5,0,11,10,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step413389 : Forces 13 101 15 [1,3,0,5,12,11,10,0,9,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413390 : Forces 13 101 15 [1,3,14,5,12,11,10,0,9,7,6,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step413391 : Forces 13 101 15 [1,3,0,5,12,11,10,14,9,7,6,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step367522 : Forces 13 101 14 [1,3,0,5,12,11,10,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step413389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287593 : Forces 13 101 13 [1,3,0,5,12,11,10,0,9,7,6,2] [] Required := by
  refine advance 9 11 ?_ step367522
  decide +kernel

theorem step287594 : Forces 13 101 13 [1,3,0,5,0,11,10,12,9,7,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step197997 : Forces 13 101 12 [1,3,0,5,0,11,10,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step287591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287592⟩, True.intro⟩, step287593⟩, True.intro⟩, True.intro⟩, step287594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197998 : Forces 13 101 12 [1,3,0,5,0,0,10,11,9,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] ?_
  decide +kernel

theorem step124038 : Forces 13 101 11 [1,3,0,5,0,0,10,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step197994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197995⟩, True.intro⟩, step197996⟩, step197997⟩, True.intro⟩, step197998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124039 : Forces 13 101 11 [1,3,0,5,0,0,0,10,9,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step67784 : Forces 13 101 10 [1,3,0,5,0,0,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step124034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124035⟩, True.intro⟩, step124036⟩, step124037⟩, step124038⟩, step124039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31910 : Forces 13 101 9 [1,3,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step67778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67779⟩, True.intro⟩, step67780⟩, step67781⟩, step67782⟩, step67783⟩, step67784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14386 : Forces 13 101 8 [1,3,0,5,0,0,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step31910
  decide +kernel

theorem step6786 : Forces 13 101 7 [1,3,0,0,5,0,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step6787 : Forces 13 101 7 [1,3,6,0,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x1965955344831468a41852082902),(1667,p 0x32aa689e318c),(555,p 0xaa689e318c)] ?_
  decide +kernel

theorem step14387 : Forces 13 101 8 [1,3,0,6,5,0,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196596534c831439882c518828c2),(1,p 0x196594d3447314318824418820c2),(1,p 0xcb29a689e318a1c318818c2)] ?_
  decide +kernel

theorem step14388 : Forces 13 101 8 [1,3,7,6,5,0,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step14389 : Forces 13 101 8 [1,3,0,6,5,7,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

end Pure13L101

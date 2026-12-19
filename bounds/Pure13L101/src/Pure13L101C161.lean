import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24272 : Forces 13 101 9 [1,2,0,6,0,0,0,0,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step24273 : Forces 13 101 9 [1,2,8,6,0,0,0,0,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step54420 : Forces 13 101 10 [1,2,0,6,8,0,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step54421 : Forces 13 101 10 [1,2,9,6,8,0,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105383 : Forces 13 101 11 [1,2,0,6,8,9,0,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step105384 : Forces 13 101 11 [1,2,10,6,8,9,0,0,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step351037 : Forces 13 101 14 [1,2,0,6,8,9,10,0,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351038 : Forces 13 101 14 [1,2,13,6,8,9,10,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351039 : Forces 13 101 14 [1,2,0,6,8,9,10,13,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step351040 : Forces 13 101 14 [1,2,0,6,8,9,10,0,13,5,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x26420e24418820c2),(5000,p 0x4210)] ?_
  decide +kernel

theorem step258609 : Forces 13 101 13 [1,2,0,6,8,9,10,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step351037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351039⟩, step351040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170979 : Forces 13 101 12 [1,2,0,6,8,9,10,0,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258609
  decide +kernel

theorem step105385 : Forces 13 101 11 [1,2,0,6,8,9,10,0,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170979
  decide +kernel

theorem step351041 : Forces 13 101 14 [1,2,0,6,8,9,0,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351042 : Forces 13 101 14 [1,2,13,6,8,9,0,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351043 : Forces 13 101 14 [1,2,0,6,8,9,13,10,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step351044 : Forces 13 101 14 [1,2,0,6,8,9,0,10,13,5,7,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258610 : Forces 13 101 13 [1,2,0,6,8,9,0,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351043⟩, True.intro⟩, step351044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170980 : Forces 13 101 12 [1,2,0,6,8,9,0,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258610
  decide +kernel

theorem step105386 : Forces 13 101 11 [1,2,0,6,8,9,0,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170980
  decide +kernel

theorem step105387 : Forces 13 101 11 [1,2,0,6,8,9,0,0,10,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0x89e39cc1c318818c2),(3334,p 0x2239ce),(3333,p 0x4210)] ?_
  decide +kernel

theorem step54422 : Forces 13 101 10 [1,2,0,6,8,9,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105385⟩, step105386⟩, step105387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105388 : Forces 13 101 11 [1,2,0,6,8,0,9,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105389 : Forces 13 101 11 [1,2,10,6,8,0,9,0,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step351045 : Forces 13 101 14 [1,2,0,6,8,10,9,0,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351046 : Forces 13 101 14 [1,2,13,6,8,10,9,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432622 : Forces 13 101 16 [1,2,0,6,8,10,9,13,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432623 : Forces 13 101 16 [1,2,15,6,8,10,9,13,0,5,7,4] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step432624 : Forces 13 101 16 [1,2,0,6,8,10,9,13,15,5,7,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step404881 : Forces 13 101 15 [1,2,0,6,8,10,9,13,0,5,7,4] [] Required := by
  refine splitGap ?_ step432622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351047 : Forces 13 101 14 [1,2,0,6,8,10,9,13,0,5,7,4] [] Required := by
  refine advance 3 5 ?_ step404881
  decide +kernel

theorem step351048 : Forces 13 101 14 [1,2,0,6,8,10,9,0,13,5,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step258611 : Forces 13 101 13 [1,2,0,6,8,10,9,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step351045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351047⟩, step351048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170981 : Forces 13 101 12 [1,2,0,6,8,10,9,0,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258611
  decide +kernel

theorem step105390 : Forces 13 101 11 [1,2,0,6,8,10,9,0,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170981
  decide +kernel

theorem step351049 : Forces 13 101 14 [1,2,0,6,8,0,9,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351050 : Forces 13 101 14 [1,2,13,6,8,0,9,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432625 : Forces 13 101 16 [1,2,0,6,8,13,9,10,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432626 : Forces 13 101 16 [1,2,15,6,8,13,9,10,0,5,7,4] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step432627 : Forces 13 101 16 [1,2,0,6,8,13,9,10,15,5,7,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step404882 : Forces 13 101 15 [1,2,0,6,8,13,9,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step432625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351051 : Forces 13 101 14 [1,2,0,6,8,13,9,10,0,5,7,4] [] Required := by
  refine advance 3 5 ?_ step404882
  decide +kernel

theorem step351052 : Forces 13 101 14 [1,2,0,6,8,0,9,10,13,5,7,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step258612 : Forces 13 101 13 [1,2,0,6,8,0,9,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351050⟩, True.intro⟩, True.intro⟩, step351051⟩, True.intro⟩, True.intro⟩, step351052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170982 : Forces 13 101 12 [1,2,0,6,8,0,9,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258612
  decide +kernel

theorem step105391 : Forces 13 101 11 [1,2,0,6,8,0,9,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170982
  decide +kernel

theorem step105392 : Forces 13 101 11 [1,2,0,6,8,0,9,0,10,5,7,4] [] Required := by
  refine priced 9 [(1,p 0x2e520e44731439882c518828c2),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step54423 : Forces 13 101 10 [1,2,0,6,8,0,9,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105389⟩, True.intro⟩, True.intro⟩, step105390⟩, True.intro⟩, step105391⟩, step105392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105393 : Forces 13 101 11 [1,2,0,6,8,0,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105394 : Forces 13 101 11 [1,2,10,6,8,0,0,9,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step351053 : Forces 13 101 14 [1,2,0,6,8,10,0,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351054 : Forces 13 101 14 [1,2,13,6,8,10,0,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432628 : Forces 13 101 16 [1,2,0,6,8,10,13,9,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432629 : Forces 13 101 16 [1,2,15,6,8,10,13,9,0,5,7,4] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step432630 : Forces 13 101 16 [1,2,0,6,8,10,13,9,15,5,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step404883 : Forces 13 101 15 [1,2,0,6,8,10,13,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step432628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351055 : Forces 13 101 14 [1,2,0,6,8,10,13,9,0,5,7,4] [] Required := by
  refine advance 3 5 ?_ step404883
  decide +kernel

theorem step351056 : Forces 13 101 14 [1,2,0,6,8,10,0,9,13,5,7,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step258613 : Forces 13 101 13 [1,2,0,6,8,10,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351055⟩, True.intro⟩, step351056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170983 : Forces 13 101 12 [1,2,0,6,8,10,0,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258613
  decide +kernel

theorem step105395 : Forces 13 101 11 [1,2,0,6,8,10,0,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170983
  decide +kernel

theorem step351057 : Forces 13 101 14 [1,2,0,6,8,0,10,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351058 : Forces 13 101 14 [1,2,13,6,8,0,10,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432631 : Forces 13 101 16 [1,2,0,6,8,13,10,9,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432632 : Forces 13 101 16 [1,2,15,6,8,13,10,9,0,5,7,4] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step432633 : Forces 13 101 16 [1,2,0,6,8,13,10,9,15,5,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step404884 : Forces 13 101 15 [1,2,0,6,8,13,10,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step432631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351059 : Forces 13 101 14 [1,2,0,6,8,13,10,9,0,5,7,4] [] Required := by
  refine advance 3 5 ?_ step404884
  decide +kernel

theorem step351060 : Forces 13 101 14 [1,2,0,6,8,0,10,9,13,5,7,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step258614 : Forces 13 101 13 [1,2,0,6,8,0,10,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351058⟩, True.intro⟩, True.intro⟩, step351059⟩, True.intro⟩, True.intro⟩, step351060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170984 : Forces 13 101 12 [1,2,0,6,8,0,10,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258614
  decide +kernel

theorem step105396 : Forces 13 101 11 [1,2,0,6,8,0,10,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170984
  decide +kernel

theorem step105397 : Forces 13 101 11 [1,2,0,6,8,0,0,9,10,5,7,4] [] Required := by
  refine priced 9999 [(833,p 0x1544831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x79a318a)] ?_
  decide +kernel

theorem step54424 : Forces 13 101 10 [1,2,0,6,8,0,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105394⟩, True.intro⟩, True.intro⟩, step105395⟩, step105396⟩, True.intro⟩, step105397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54425 : Forces 13 101 10 [1,2,0,6,8,0,0,0,9,5,7,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step24274 : Forces 13 101 9 [1,2,0,6,8,0,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54421⟩, True.intro⟩, True.intro⟩, step54422⟩, step54423⟩, step54424⟩, step54425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54426 : Forces 13 101 10 [1,2,0,6,0,8,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54427 : Forces 13 101 10 [1,2,9,6,0,8,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105398 : Forces 13 101 11 [1,2,0,6,9,8,0,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step105399 : Forces 13 101 11 [1,2,10,6,9,8,0,0,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step351061 : Forces 13 101 14 [1,2,0,6,9,8,10,0,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351062 : Forces 13 101 14 [1,2,13,6,9,8,10,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351063 : Forces 13 101 14 [1,2,0,6,9,8,10,13,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step351064 : Forces 13 101 14 [1,2,0,6,9,8,10,0,13,5,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step258615 : Forces 13 101 13 [1,2,0,6,9,8,10,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step351061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351063⟩, step351064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170985 : Forces 13 101 12 [1,2,0,6,9,8,10,0,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258615
  decide +kernel

theorem step105400 : Forces 13 101 11 [1,2,0,6,9,8,10,0,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170985
  decide +kernel

theorem step351065 : Forces 13 101 14 [1,2,0,6,9,8,0,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351066 : Forces 13 101 14 [1,2,13,6,9,8,0,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351067 : Forces 13 101 14 [1,2,0,6,9,8,13,10,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step351068 : Forces 13 101 14 [1,2,0,6,9,8,0,10,13,5,7,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258616 : Forces 13 101 13 [1,2,0,6,9,8,0,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351067⟩, True.intro⟩, step351068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170986 : Forces 13 101 12 [1,2,0,6,9,8,0,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258616
  decide +kernel

theorem step105401 : Forces 13 101 11 [1,2,0,6,9,8,0,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170986
  decide +kernel

theorem step105402 : Forces 13 101 11 [1,2,0,6,9,8,0,0,10,5,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54428 : Forces 13 101 10 [1,2,0,6,9,8,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105400⟩, step105401⟩, step105402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105403 : Forces 13 101 11 [1,2,0,6,0,8,9,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105404 : Forces 13 101 11 [1,2,10,6,0,8,9,0,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step105405 : Forces 13 101 11 [1,2,0,6,10,8,9,0,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step351069 : Forces 13 101 14 [1,2,0,6,0,8,9,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351070 : Forces 13 101 14 [1,2,13,6,0,8,9,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351071 : Forces 13 101 14 [1,2,0,6,13,8,9,10,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step351072 : Forces 13 101 14 [1,2,0,6,0,8,9,10,13,5,7,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step258617 : Forces 13 101 13 [1,2,0,6,0,8,9,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351070⟩, True.intro⟩, step351071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170987 : Forces 13 101 12 [1,2,0,6,0,8,9,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258617
  decide +kernel

theorem step105406 : Forces 13 101 11 [1,2,0,6,0,8,9,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170987
  decide +kernel

theorem step105407 : Forces 13 101 11 [1,2,0,6,0,8,9,0,10,5,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step54429 : Forces 13 101 10 [1,2,0,6,0,8,9,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105404⟩, True.intro⟩, step105405⟩, True.intro⟩, True.intro⟩, step105406⟩, step105407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105408 : Forces 13 101 11 [1,2,0,6,0,8,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105409 : Forces 13 101 11 [1,2,10,6,0,8,0,9,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step105410 : Forces 13 101 11 [1,2,0,6,10,8,0,9,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step351073 : Forces 13 101 14 [1,2,0,6,0,8,10,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351074 : Forces 13 101 14 [1,2,13,6,0,8,10,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351075 : Forces 13 101 14 [1,2,0,6,13,8,10,9,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step351076 : Forces 13 101 14 [1,2,0,6,0,8,10,9,13,5,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step258618 : Forces 13 101 13 [1,2,0,6,0,8,10,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351074⟩, True.intro⟩, step351075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170988 : Forces 13 101 12 [1,2,0,6,0,8,10,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258618
  decide +kernel

theorem step105411 : Forces 13 101 11 [1,2,0,6,0,8,10,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170988
  decide +kernel

theorem step105412 : Forces 13 101 11 [1,2,0,6,0,8,0,9,10,5,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step54430 : Forces 13 101 10 [1,2,0,6,0,8,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105409⟩, True.intro⟩, step105410⟩, True.intro⟩, step105411⟩, True.intro⟩, step105412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54431 : Forces 13 101 10 [1,2,0,6,0,8,0,0,9,5,7,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24275 : Forces 13 101 9 [1,2,0,6,0,8,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54427⟩, True.intro⟩, step54428⟩, True.intro⟩, step54429⟩, step54430⟩, step54431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54432 : Forces 13 101 10 [1,2,0,6,0,0,8,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54433 : Forces 13 101 10 [1,2,9,6,0,0,8,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105413 : Forces 13 101 11 [1,2,0,6,9,0,8,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105414 : Forces 13 101 11 [1,2,10,6,9,0,8,0,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step351077 : Forces 13 101 14 [1,2,0,6,9,10,8,0,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351078 : Forces 13 101 14 [1,2,13,6,9,10,8,0,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404885 : Forces 13 101 15 [1,2,0,6,9,10,8,13,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404886 : Forces 13 101 15 [1,2,14,6,9,10,8,13,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404887 : Forces 13 101 15 [1,2,0,6,9,10,8,13,14,5,7,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step351079 : Forces 13 101 14 [1,2,0,6,9,10,8,13,0,5,7,4] [] Required := by
  refine splitGap ?_ step404885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351080 : Forces 13 101 14 [1,2,0,6,9,10,8,0,13,5,7,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step258619 : Forces 13 101 13 [1,2,0,6,9,10,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step351077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351079⟩, step351080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170989 : Forces 13 101 12 [1,2,0,6,9,10,8,0,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258619
  decide +kernel

theorem step105415 : Forces 13 101 11 [1,2,0,6,9,10,8,0,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170989
  decide +kernel

theorem step351081 : Forces 13 101 14 [1,2,0,6,9,0,8,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351082 : Forces 13 101 14 [1,2,13,6,9,0,8,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404888 : Forces 13 101 15 [1,2,0,6,9,13,8,10,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404889 : Forces 13 101 15 [1,2,14,6,9,13,8,10,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404890 : Forces 13 101 15 [1,2,0,6,9,13,8,10,14,5,7,4] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step351083 : Forces 13 101 14 [1,2,0,6,9,13,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step404888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351084 : Forces 13 101 14 [1,2,0,6,9,0,8,10,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step258620 : Forces 13 101 13 [1,2,0,6,9,0,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351082⟩, True.intro⟩, True.intro⟩, step351083⟩, True.intro⟩, True.intro⟩, step351084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170990 : Forces 13 101 12 [1,2,0,6,9,0,8,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258620
  decide +kernel

theorem step105416 : Forces 13 101 11 [1,2,0,6,9,0,8,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170990
  decide +kernel

theorem step105417 : Forces 13 101 11 [1,2,0,6,9,0,8,0,10,5,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54434 : Forces 13 101 10 [1,2,0,6,9,0,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105414⟩, True.intro⟩, True.intro⟩, step105415⟩, True.intro⟩, step105416⟩, step105417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105418 : Forces 13 101 11 [1,2,0,6,0,9,8,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105419 : Forces 13 101 11 [1,2,10,6,0,9,8,0,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step105420 : Forces 13 101 11 [1,2,0,6,10,9,8,0,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step351085 : Forces 13 101 14 [1,2,0,6,0,9,8,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351086 : Forces 13 101 14 [1,2,13,6,0,9,8,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404891 : Forces 13 101 15 [1,2,0,6,13,9,8,10,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404892 : Forces 13 101 15 [1,2,14,6,13,9,8,10,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404893 : Forces 13 101 15 [1,2,0,6,13,9,8,10,14,5,7,4] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step351087 : Forces 13 101 14 [1,2,0,6,13,9,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step404891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351088 : Forces 13 101 14 [1,2,0,6,0,9,8,10,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step258621 : Forces 13 101 13 [1,2,0,6,0,9,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351086⟩, True.intro⟩, step351087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170991 : Forces 13 101 12 [1,2,0,6,0,9,8,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258621
  decide +kernel

theorem step105421 : Forces 13 101 11 [1,2,0,6,0,9,8,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170991
  decide +kernel

theorem step105422 : Forces 13 101 11 [1,2,0,6,0,9,8,0,10,5,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step54435 : Forces 13 101 10 [1,2,0,6,0,9,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105419⟩, True.intro⟩, step105420⟩, True.intro⟩, True.intro⟩, step105421⟩, step105422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105423 : Forces 13 101 11 [1,2,0,6,0,0,8,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105424 : Forces 13 101 11 [1,2,10,6,0,0,8,9,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step105425 : Forces 13 101 11 [1,2,0,6,10,0,8,9,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step351089 : Forces 13 101 14 [1,2,0,6,0,10,8,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351090 : Forces 13 101 14 [1,2,13,6,0,10,8,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404894 : Forces 13 101 15 [1,2,0,6,13,10,8,9,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404895 : Forces 13 101 15 [1,2,14,6,13,10,8,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404896 : Forces 13 101 15 [1,2,0,6,13,10,8,9,14,5,7,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step351091 : Forces 13 101 14 [1,2,0,6,13,10,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step404894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351092 : Forces 13 101 14 [1,2,0,6,0,10,8,9,13,5,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step258622 : Forces 13 101 13 [1,2,0,6,0,10,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351090⟩, True.intro⟩, step351091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170992 : Forces 13 101 12 [1,2,0,6,0,10,8,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258622
  decide +kernel

theorem step105426 : Forces 13 101 11 [1,2,0,6,0,10,8,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170992
  decide +kernel

theorem step105427 : Forces 13 101 11 [1,2,0,6,0,0,8,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step54436 : Forces 13 101 10 [1,2,0,6,0,0,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105424⟩, True.intro⟩, step105425⟩, step105426⟩, True.intro⟩, True.intro⟩, step105427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54437 : Forces 13 101 10 [1,2,0,6,0,0,8,0,9,5,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24276 : Forces 13 101 9 [1,2,0,6,0,0,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54433⟩, True.intro⟩, step54434⟩, step54435⟩, True.intro⟩, step54436⟩, step54437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54438 : Forces 13 101 10 [1,2,0,6,0,0,0,8,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step54439 : Forces 13 101 10 [1,2,9,6,0,0,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105428 : Forces 13 101 11 [1,2,0,6,9,0,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105429 : Forces 13 101 11 [1,2,10,6,9,0,0,8,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step351093 : Forces 13 101 14 [1,2,0,6,9,10,0,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351094 : Forces 13 101 14 [1,2,13,6,9,10,0,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404897 : Forces 13 101 15 [1,2,0,6,9,10,13,8,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404898 : Forces 13 101 15 [1,2,14,6,9,10,13,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404899 : Forces 13 101 15 [1,2,0,6,9,10,13,8,14,5,7,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step351095 : Forces 13 101 14 [1,2,0,6,9,10,13,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step404897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351096 : Forces 13 101 14 [1,2,0,6,9,10,0,8,13,5,7,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step258623 : Forces 13 101 13 [1,2,0,6,9,10,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351095⟩, True.intro⟩, step351096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170993 : Forces 13 101 12 [1,2,0,6,9,10,0,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258623
  decide +kernel

theorem step105430 : Forces 13 101 11 [1,2,0,6,9,10,0,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170993
  decide +kernel

theorem step351097 : Forces 13 101 14 [1,2,0,6,9,0,10,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351098 : Forces 13 101 14 [1,2,13,6,9,0,10,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404900 : Forces 13 101 15 [1,2,0,6,9,13,10,8,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404901 : Forces 13 101 15 [1,2,14,6,9,13,10,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404902 : Forces 13 101 15 [1,2,0,6,9,13,10,8,14,5,7,4] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step351099 : Forces 13 101 14 [1,2,0,6,9,13,10,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step404900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351100 : Forces 13 101 14 [1,2,0,6,9,0,10,8,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step258624 : Forces 13 101 13 [1,2,0,6,9,0,10,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351098⟩, True.intro⟩, True.intro⟩, step351099⟩, True.intro⟩, True.intro⟩, step351100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170994 : Forces 13 101 12 [1,2,0,6,9,0,10,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258624
  decide +kernel

theorem step105431 : Forces 13 101 11 [1,2,0,6,9,0,10,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170994
  decide +kernel

theorem step105432 : Forces 13 101 11 [1,2,0,6,9,0,0,8,10,5,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54440 : Forces 13 101 10 [1,2,0,6,9,0,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105429⟩, True.intro⟩, True.intro⟩, step105430⟩, step105431⟩, True.intro⟩, step105432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105433 : Forces 13 101 11 [1,2,0,6,0,9,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105434 : Forces 13 101 11 [1,2,10,6,0,9,0,8,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step105435 : Forces 13 101 11 [1,2,0,6,10,9,0,8,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step351101 : Forces 13 101 14 [1,2,0,6,0,9,10,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351102 : Forces 13 101 14 [1,2,13,6,0,9,10,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351103 : Forces 13 101 14 [1,2,0,6,13,9,10,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step351104 : Forces 13 101 14 [1,2,0,6,0,9,10,8,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step258625 : Forces 13 101 13 [1,2,0,6,0,9,10,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351102⟩, True.intro⟩, step351103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170995 : Forces 13 101 12 [1,2,0,6,0,9,10,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258625
  decide +kernel

theorem step105436 : Forces 13 101 11 [1,2,0,6,0,9,10,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170995
  decide +kernel

theorem step105437 : Forces 13 101 11 [1,2,0,6,0,9,0,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54441 : Forces 13 101 10 [1,2,0,6,0,9,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105434⟩, True.intro⟩, step105435⟩, True.intro⟩, step105436⟩, True.intro⟩, step105437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105438 : Forces 13 101 11 [1,2,0,6,0,0,9,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step105439 : Forces 13 101 11 [1,2,10,6,0,0,9,8,0,5,7,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step105440 : Forces 13 101 11 [1,2,0,6,10,0,9,8,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step351105 : Forces 13 101 14 [1,2,0,6,0,10,9,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351106 : Forces 13 101 14 [1,2,13,6,0,10,9,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351107 : Forces 13 101 14 [1,2,0,6,13,10,9,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step351108 : Forces 13 101 14 [1,2,0,6,0,10,9,8,13,5,7,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step258626 : Forces 13 101 13 [1,2,0,6,0,10,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351106⟩, True.intro⟩, step351107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170996 : Forces 13 101 12 [1,2,0,6,0,10,9,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258626
  decide +kernel

theorem step105441 : Forces 13 101 11 [1,2,0,6,0,10,9,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step170996
  decide +kernel

theorem step105442 : Forces 13 101 11 [1,2,0,6,0,0,9,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step54442 : Forces 13 101 10 [1,2,0,6,0,0,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105439⟩, True.intro⟩, step105440⟩, step105441⟩, True.intro⟩, True.intro⟩, step105442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54443 : Forces 13 101 10 [1,2,0,6,0,0,0,8,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24277 : Forces 13 101 9 [1,2,0,6,0,0,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step54438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54439⟩, True.intro⟩, step54440⟩, step54441⟩, step54442⟩, True.intro⟩, step54443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24278 : Forces 13 101 9 [1,2,0,6,0,0,0,0,8,5,7,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10996 : Forces 13 101 8 [1,2,0,6,0,0,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step24272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24273⟩, True.intro⟩, step24274⟩, step24275⟩, step24276⟩, step24277⟩, step24278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10997 : Forces 13 101 8 [1,2,0,0,6,0,0,0,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10998 : Forces 13 101 8 [1,2,7,0,6,0,0,0,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b51955544831468a41852082902),(1,p 0x64b5a89a279a318a)] ?_
  decide +kernel

theorem step24279 : Forces 13 101 9 [1,2,0,7,6,0,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step24280 : Forces 13 101 9 [1,2,8,7,6,0,0,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step24281 : Forces 13 101 9 [1,2,0,7,6,8,0,0,0,5,0,4] [] Required := by
  refine priced 10002 [(667,p 0x64c5a8cb2a92730839441c834618830c2),(333,p 0x64c5a8caa890730739439c824418820c2),(333,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step24282 : Forces 13 101 9 [1,2,0,7,6,0,8,0,0,5,0,4] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step24283 : Forces 13 101 9 [1,2,0,7,6,0,0,8,0,5,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step24284 : Forces 13 101 9 [1,2,0,7,6,0,0,0,8,5,0,4] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step24285 : Forces 13 101 9 [1,2,0,7,6,0,0,0,0,5,8,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step10999 : Forces 13 101 8 [1,2,0,7,6,0,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24280⟩, True.intro⟩, True.intro⟩, step24281⟩, step24282⟩, step24283⟩, step24284⟩, True.intro⟩, step24285⟩, True.intro⟩
  decide +kernel

theorem step24286 : Forces 13 101 9 [1,2,0,0,6,7,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step24287 : Forces 13 101 9 [1,2,8,0,6,7,0,0,0,5,0,4] [] Required := by
  refine priced 10003 [(741,p 0x64c5a8cb2a92730839478c41862083102),(370,p 0x3262d45513c73982108),(370,p 0x192d6a2a89e39cc),(371,p 0xc5ac9a239ce),(741,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step24288 : Forces 13 101 9 [1,2,0,8,6,7,0,0,0,5,0,4] [] Required := by
  refine priced 10001 [(526,p 0x64c5a8cb2a92730839441c834618830c2),(176,p 0x64c5a8cb2a92730839439c834618830c2),(175,p 0x64c5a8caa990730839439c82c518828c2),(527,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step54444 : Forces 13 101 10 [1,2,0,0,6,7,8,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step54445 : Forces 13 101 10 [1,2,9,0,6,7,8,0,0,5,0,4] [] Required := by
  refine priced 5000 [(330,p 0x3262d4655290712830841478a41852082902),(236,p 0xc98b5154c841c58841842082102),(283,p 0xc98b5154c841c2108),(236,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step54446 : Forces 13 101 10 [1,2,0,9,6,7,8,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step54447 : Forces 13 101 10 [1,2,0,0,6,7,8,9,0,5,0,4] [] Required := by
  refine priced 10006 [(556,p 0x19316a326250292714931134618830c2),(1111,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step105443 : Forces 13 101 11 [1,2,0,0,6,7,8,0,9,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105444 : Forces 13 101 11 [1,2,10,0,6,7,8,0,9,5,0,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step105445 : Forces 13 101 11 [1,2,0,10,6,7,8,0,9,5,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105446 : Forces 13 101 11 [1,2,0,0,6,7,8,10,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step105447 : Forces 13 101 11 [1,2,0,0,6,7,8,0,9,5,10,4] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step54448 : Forces 13 101 10 [1,2,0,0,6,7,8,0,9,5,0,4] [] Required := by
  refine splitGap ?_ step105443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105444⟩, step105445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105446⟩, True.intro⟩, True.intro⟩, step105447⟩, True.intro⟩
  decide +kernel

theorem step54449 : Forces 13 101 10 [1,2,0,0,6,7,8,0,0,5,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24289 : Forces 13 101 9 [1,2,0,0,6,7,8,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54445⟩, step54446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54447⟩, step54448⟩, True.intro⟩, step54449⟩, True.intro⟩
  decide +kernel

theorem step54450 : Forces 13 101 10 [1,2,0,0,6,7,0,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step54451 : Forces 13 101 10 [1,2,9,0,6,7,0,8,0,5,0,4] [] Required := by
  refine priced 5002 [(349,p 0x3262d464c4a0a92730839478c41862083102),(116,p 0x19316a2a4a504473982108),(349,p 0x64c5a852524473982108),(116,p 0xc96b5094a439ce)] ?_
  decide +kernel

theorem step54452 : Forces 13 101 10 [1,2,0,9,6,7,0,8,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step54453 : Forces 13 101 10 [1,2,0,0,6,7,9,8,0,5,0,4] [] Required := by
  refine priced 10006 [(556,p 0x19316a326250292714931134618830c2),(1111,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step54454 : Forces 13 101 10 [1,2,0,0,6,7,0,8,9,5,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step54455 : Forces 13 101 10 [1,2,0,0,6,7,0,8,0,5,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24290 : Forces 13 101 9 [1,2,0,0,6,7,0,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54451⟩, step54452⟩, True.intro⟩, True.intro⟩, step54453⟩, True.intro⟩, step54454⟩, True.intro⟩, step54455⟩, True.intro⟩
  decide +kernel

theorem step24291 : Forces 13 101 9 [1,2,0,0,6,7,0,0,8,5,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step24292 : Forces 13 101 9 [1,2,0,0,6,7,0,0,0,5,8,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step11000 : Forces 13 101 8 [1,2,0,0,6,7,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24287⟩, step24288⟩, True.intro⟩, True.intro⟩, step24289⟩, step24290⟩, step24291⟩, True.intro⟩, step24292⟩, True.intro⟩
  decide +kernel

end Pure13L101

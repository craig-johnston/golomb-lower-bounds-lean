import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step74449 : Forces 13 101 10 [1,4,0,3,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step74450 : Forces 13 101 10 [1,4,9,3,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step134250 : Forces 13 101 11 [1,4,0,3,9,0,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step134251 : Forces 13 101 11 [1,4,10,3,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step210405 : Forces 13 101 12 [1,4,0,3,9,10,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step210406 : Forces 13 101 12 [1,4,11,3,9,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 4 4 6 19 ?_
  decide +kernel

theorem step376800 : Forces 13 101 14 [1,4,0,3,9,10,11,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step376801 : Forces 13 101 14 [1,4,13,3,9,10,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step418076 : Forces 13 101 15 [1,4,0,3,9,10,11,7,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418077 : Forces 13 101 15 [1,4,14,3,9,10,11,7,13,0,6,2] [] Required := by
  refine collision 0 5 6 9 31 ?_
  decide +kernel

theorem step418078 : Forces 13 101 15 [1,4,0,3,9,10,11,7,13,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step376802 : Forces 13 101 14 [1,4,0,3,9,10,11,7,13,0,6,2] [] Required := by
  refine splitGap ?_ step418076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376803 : Forces 13 101 14 [1,4,0,3,9,10,11,7,0,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step302860 : Forces 13 101 13 [1,4,0,3,9,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step376800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376802⟩, step376803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210407 : Forces 13 101 12 [1,4,0,3,9,10,11,7,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302860
  decide +kernel

theorem step376804 : Forces 13 101 14 [1,4,0,3,9,10,0,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step376805 : Forces 13 101 14 [1,4,13,3,9,10,0,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step418079 : Forces 13 101 15 [1,4,0,3,9,10,13,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418080 : Forces 13 101 15 [1,4,14,3,9,10,13,7,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step418081 : Forces 13 101 15 [1,4,0,3,9,10,13,7,11,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step376806 : Forces 13 101 14 [1,4,0,3,9,10,13,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step418079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376807 : Forces 13 101 14 [1,4,0,3,9,10,0,7,11,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step302861 : Forces 13 101 13 [1,4,0,3,9,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step376804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376806⟩, True.intro⟩, True.intro⟩, step376807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210408 : Forces 13 101 12 [1,4,0,3,9,10,0,7,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302861
  decide +kernel

theorem step210409 : Forces 13 101 12 [1,4,0,3,9,10,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step134252 : Forces 13 101 11 [1,4,0,3,9,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step210405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210407⟩, True.intro⟩, step210408⟩, step210409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210410 : Forces 13 101 12 [1,4,0,3,9,0,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step210411 : Forces 13 101 12 [1,4,11,3,9,0,10,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step376808 : Forces 13 101 14 [1,4,0,3,9,11,10,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step376809 : Forces 13 101 14 [1,4,13,3,9,11,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step376810 : Forces 13 101 14 [1,4,0,3,9,11,10,7,13,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step376811 : Forces 13 101 14 [1,4,0,3,9,11,10,7,0,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step302862 : Forces 13 101 13 [1,4,0,3,9,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step376808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376810⟩, step376811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210412 : Forces 13 101 12 [1,4,0,3,9,11,10,7,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302862
  decide +kernel

theorem step376812 : Forces 13 101 14 [1,4,0,3,9,0,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376813 : Forces 13 101 14 [1,4,13,3,9,0,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step418082 : Forces 13 101 15 [1,4,0,3,9,13,10,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418083 : Forces 13 101 15 [1,4,14,3,9,13,10,7,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step418084 : Forces 13 101 15 [1,4,0,3,9,13,10,7,11,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376814 : Forces 13 101 14 [1,4,0,3,9,13,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step418082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418085 : Forces 13 101 15 [1,4,0,3,9,0,10,7,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418086 : Forces 13 101 15 [1,4,14,3,9,0,10,7,11,13,6,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step418087 : Forces 13 101 15 [1,4,0,3,9,14,10,7,11,13,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step376815 : Forces 13 101 14 [1,4,0,3,9,0,10,7,11,13,6,2] [] Required := by
  refine splitGap ?_ step418085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418086⟩, True.intro⟩, True.intro⟩, step418087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302863 : Forces 13 101 13 [1,4,0,3,9,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step376812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376813⟩, True.intro⟩, True.intro⟩, step376814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210413 : Forces 13 101 12 [1,4,0,3,9,0,10,7,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302863
  decide +kernel

theorem step210414 : Forces 13 101 12 [1,4,0,3,9,0,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step134253 : Forces 13 101 11 [1,4,0,3,9,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step210410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210411⟩, True.intro⟩, True.intro⟩, step210412⟩, True.intro⟩, True.intro⟩, step210413⟩, step210414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210415 : Forces 13 101 12 [1,4,0,3,9,0,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step210416 : Forces 13 101 12 [1,4,11,3,9,0,0,7,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step376816 : Forces 13 101 14 [1,4,0,3,9,11,0,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step376817 : Forces 13 101 14 [1,4,13,3,9,11,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step376818 : Forces 13 101 14 [1,4,0,3,9,11,13,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step376819 : Forces 13 101 14 [1,4,0,3,9,11,0,7,10,13,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step302864 : Forces 13 101 13 [1,4,0,3,9,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step376816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376818⟩, True.intro⟩, True.intro⟩, step376819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210417 : Forces 13 101 12 [1,4,0,3,9,11,0,7,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302864
  decide +kernel

theorem step376820 : Forces 13 101 14 [1,4,0,3,9,0,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376821 : Forces 13 101 14 [1,4,13,3,9,0,11,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step418088 : Forces 13 101 15 [1,4,0,3,9,13,11,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418089 : Forces 13 101 15 [1,4,14,3,9,13,11,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step418090 : Forces 13 101 15 [1,4,0,3,9,13,11,7,10,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376822 : Forces 13 101 14 [1,4,0,3,9,13,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step418088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418091 : Forces 13 101 15 [1,4,0,3,9,0,11,7,10,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418092 : Forces 13 101 15 [1,4,14,3,9,0,11,7,10,13,6,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step418093 : Forces 13 101 15 [1,4,0,3,9,14,11,7,10,13,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step376823 : Forces 13 101 14 [1,4,0,3,9,0,11,7,10,13,6,2] [] Required := by
  refine splitGap ?_ step418091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418092⟩, True.intro⟩, True.intro⟩, step418093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302865 : Forces 13 101 13 [1,4,0,3,9,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step376820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376821⟩, True.intro⟩, True.intro⟩, step376822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210418 : Forces 13 101 12 [1,4,0,3,9,0,11,7,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step302865
  decide +kernel

theorem step210419 : Forces 13 101 12 [1,4,0,3,9,0,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134254 : Forces 13 101 11 [1,4,0,3,9,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step210415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210416⟩, True.intro⟩, True.intro⟩, step210417⟩, step210418⟩, True.intro⟩, True.intro⟩, step210419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210420 : Forces 13 101 12 [1,4,0,3,9,0,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step210421 : Forces 13 101 12 [1,4,11,3,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step376824 : Forces 13 101 14 [1,4,0,3,9,11,0,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step376825 : Forces 13 101 14 [1,4,13,3,9,11,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step376826 : Forces 13 101 14 [1,4,0,3,9,11,13,7,0,10,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step376827 : Forces 13 101 14 [1,4,0,3,9,11,0,7,13,10,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step302866 : Forces 13 101 13 [1,4,0,3,9,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step376824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376826⟩, True.intro⟩, step376827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210422 : Forces 13 101 12 [1,4,0,3,9,11,0,7,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step302866
  decide +kernel

theorem step210423 : Forces 13 101 12 [1,4,0,3,9,0,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step210424 : Forces 13 101 12 [1,4,0,3,9,0,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step134255 : Forces 13 101 11 [1,4,0,3,9,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step210420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210421⟩, True.intro⟩, True.intro⟩, step210422⟩, step210423⟩, True.intro⟩, step210424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74451 : Forces 13 101 10 [1,4,0,3,9,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step134250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134251⟩, True.intro⟩, True.intro⟩, step134252⟩, step134253⟩, True.intro⟩, step134254⟩, step134255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134256 : Forces 13 101 11 [1,4,0,3,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134257 : Forces 13 101 11 [1,4,10,3,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step210425 : Forces 13 101 12 [1,4,0,3,10,9,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step210426 : Forces 13 101 12 [1,4,11,3,10,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 4 4 6 19 ?_
  decide +kernel

theorem step302867 : Forces 13 101 13 [1,4,0,3,10,9,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302868 : Forces 13 101 13 [1,4,12,3,10,9,11,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 7 20 ?_
  decide +kernel

theorem step302869 : Forces 13 101 13 [1,4,0,3,10,9,11,7,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step302870 : Forces 13 101 13 [1,4,0,3,10,9,11,7,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step210427 : Forces 13 101 12 [1,4,0,3,10,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step302867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302869⟩, step302870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302871 : Forces 13 101 13 [1,4,0,3,10,9,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302872 : Forces 13 101 13 [1,4,12,3,10,9,0,7,11,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step302873 : Forces 13 101 13 [1,4,0,3,10,9,12,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step302874 : Forces 13 101 13 [1,4,0,3,10,9,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step210428 : Forces 13 101 12 [1,4,0,3,10,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step302871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302873⟩, True.intro⟩, True.intro⟩, step302874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210429 : Forces 13 101 12 [1,4,0,3,10,9,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step134258 : Forces 13 101 11 [1,4,0,3,10,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step210425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210427⟩, True.intro⟩, step210428⟩, step210429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210430 : Forces 13 101 12 [1,4,0,3,0,9,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210431 : Forces 13 101 12 [1,4,11,3,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 7 19 ?_
  decide +kernel

theorem step302875 : Forces 13 101 13 [1,4,0,3,11,9,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302876 : Forces 13 101 13 [1,4,12,3,11,9,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step302877 : Forces 13 101 13 [1,4,0,3,11,9,10,7,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step302878 : Forces 13 101 13 [1,4,0,3,11,9,10,7,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step210432 : Forces 13 101 12 [1,4,0,3,11,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step302875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302877⟩, step302878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302879 : Forces 13 101 13 [1,4,0,3,0,9,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302880 : Forces 13 101 13 [1,4,12,3,0,9,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step376828 : Forces 13 101 14 [1,4,0,3,12,9,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376829 : Forces 13 101 14 [1,4,13,3,12,9,10,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step376830 : Forces 13 101 14 [1,4,0,3,12,9,10,7,11,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step302881 : Forces 13 101 13 [1,4,0,3,12,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step376828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302882 : Forces 13 101 13 [1,4,0,3,0,9,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step210433 : Forces 13 101 12 [1,4,0,3,0,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step302879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302880⟩, True.intro⟩, step302881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210434 : Forces 13 101 12 [1,4,0,3,0,9,10,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step134259 : Forces 13 101 11 [1,4,0,3,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step210430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210431⟩, True.intro⟩, step210432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210433⟩, step210434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210435 : Forces 13 101 12 [1,4,0,3,0,9,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210436 : Forces 13 101 12 [1,4,11,3,0,9,0,7,10,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step302883 : Forces 13 101 13 [1,4,0,3,11,9,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302884 : Forces 13 101 13 [1,4,12,3,11,9,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step376831 : Forces 13 101 14 [1,4,0,3,11,9,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376832 : Forces 13 101 14 [1,4,13,3,11,9,12,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step376833 : Forces 13 101 14 [1,4,0,3,11,9,12,7,10,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step302885 : Forces 13 101 13 [1,4,0,3,11,9,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step376831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302886 : Forces 13 101 13 [1,4,0,3,11,9,0,7,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step210437 : Forces 13 101 12 [1,4,0,3,11,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step302883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302885⟩, True.intro⟩, True.intro⟩, step302886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302887 : Forces 13 101 13 [1,4,0,3,0,9,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302888 : Forces 13 101 13 [1,4,12,3,0,9,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step376834 : Forces 13 101 14 [1,4,0,3,12,9,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376835 : Forces 13 101 14 [1,4,13,3,12,9,11,7,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step376836 : Forces 13 101 14 [1,4,0,3,12,9,11,7,10,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step302889 : Forces 13 101 13 [1,4,0,3,12,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step376834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302890 : Forces 13 101 13 [1,4,0,3,0,9,11,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step210438 : Forces 13 101 12 [1,4,0,3,0,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step302887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302888⟩, True.intro⟩, step302889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210439 : Forces 13 101 12 [1,4,0,3,0,9,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134260 : Forces 13 101 11 [1,4,0,3,0,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step210435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210436⟩, True.intro⟩, step210437⟩, True.intro⟩, step210438⟩, True.intro⟩, True.intro⟩, step210439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210440 : Forces 13 101 12 [1,4,0,3,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210441 : Forces 13 101 12 [1,4,11,3,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step302891 : Forces 13 101 13 [1,4,0,3,11,9,0,7,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302892 : Forces 13 101 13 [1,4,12,3,11,9,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step376837 : Forces 13 101 14 [1,4,0,3,11,9,12,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376838 : Forces 13 101 14 [1,4,13,3,11,9,12,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step376839 : Forces 13 101 14 [1,4,0,3,11,9,12,7,13,10,6,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step302893 : Forces 13 101 13 [1,4,0,3,11,9,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step376837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376840 : Forces 13 101 14 [1,4,0,3,11,9,0,7,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376841 : Forces 13 101 14 [1,4,13,3,11,9,0,7,12,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step376842 : Forces 13 101 14 [1,4,0,3,11,9,13,7,12,10,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step302894 : Forces 13 101 13 [1,4,0,3,11,9,0,7,12,10,6,2] [] Required := by
  refine splitGap ?_ step376840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210442 : Forces 13 101 12 [1,4,0,3,11,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step302891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302893⟩, True.intro⟩, step302894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210443 : Forces 13 101 12 [1,4,0,3,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step210444 : Forces 13 101 12 [1,4,0,3,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step134261 : Forces 13 101 11 [1,4,0,3,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step210440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210441⟩, True.intro⟩, step210442⟩, True.intro⟩, step210443⟩, True.intro⟩, step210444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74452 : Forces 13 101 10 [1,4,0,3,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step134256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134257⟩, True.intro⟩, step134258⟩, True.intro⟩, step134259⟩, True.intro⟩, step134260⟩, step134261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134262 : Forces 13 101 11 [1,4,0,3,0,0,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134263 : Forces 13 101 11 [1,4,10,3,0,0,9,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32992940949c89a2948),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step210445 : Forces 13 101 12 [1,4,0,3,10,0,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step210446 : Forces 13 101 12 [1,4,11,3,10,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step302895 : Forces 13 101 13 [1,4,0,3,10,11,9,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302896 : Forces 13 101 13 [1,4,12,3,10,11,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step418094 : Forces 13 101 15 [1,4,0,3,10,11,9,7,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418095 : Forces 13 101 15 [1,4,14,3,10,11,9,7,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step418096 : Forces 13 101 15 [1,4,0,3,10,11,9,7,12,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step376843 : Forces 13 101 14 [1,4,0,3,10,11,9,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step418094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302897 : Forces 13 101 13 [1,4,0,3,10,11,9,7,12,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376843
  decide +kernel

theorem step302898 : Forces 13 101 13 [1,4,0,3,10,11,9,7,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step210447 : Forces 13 101 12 [1,4,0,3,10,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step302895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302897⟩, step302898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302899 : Forces 13 101 13 [1,4,0,3,10,0,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302900 : Forces 13 101 13 [1,4,12,3,10,0,9,7,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step418097 : Forces 13 101 15 [1,4,0,3,10,12,9,7,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418098 : Forces 13 101 15 [1,4,14,3,10,12,9,7,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step418099 : Forces 13 101 15 [1,4,0,3,10,12,9,7,11,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376844 : Forces 13 101 14 [1,4,0,3,10,12,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step418097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302901 : Forces 13 101 13 [1,4,0,3,10,12,9,7,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376844
  decide +kernel

theorem step302902 : Forces 13 101 13 [1,4,0,3,10,0,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step210448 : Forces 13 101 12 [1,4,0,3,10,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step302899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302900⟩, True.intro⟩, True.intro⟩, step302901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302903 : Forces 13 101 13 [1,4,0,3,10,0,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302904 : Forces 13 101 13 [1,4,12,3,10,0,9,7,0,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step418100 : Forces 13 101 15 [1,4,0,3,10,12,9,7,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418101 : Forces 13 101 15 [1,4,14,3,10,12,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418102 : Forces 13 101 15 [1,4,0,3,10,12,9,7,14,11,6,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step376845 : Forces 13 101 14 [1,4,0,3,10,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step418100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302905 : Forces 13 101 13 [1,4,0,3,10,12,9,7,0,11,6,2] [] Required := by
  refine advance 3 5 ?_ step376845
  decide +kernel

theorem step302906 : Forces 13 101 13 [1,4,0,3,10,0,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step210449 : Forces 13 101 12 [1,4,0,3,10,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step302903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302904⟩, True.intro⟩, True.intro⟩, step302905⟩, True.intro⟩, True.intro⟩, step302906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134264 : Forces 13 101 11 [1,4,0,3,10,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step210445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210446⟩, True.intro⟩, True.intro⟩, step210447⟩, True.intro⟩, True.intro⟩, step210448⟩, step210449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210450 : Forces 13 101 12 [1,4,0,3,0,10,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210451 : Forces 13 101 12 [1,4,11,3,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step302907 : Forces 13 101 13 [1,4,0,3,11,10,9,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302908 : Forces 13 101 13 [1,4,12,3,11,10,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302909 : Forces 13 101 13 [1,4,0,3,11,10,9,7,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step376846 : Forces 13 101 14 [1,4,0,3,11,10,9,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376847 : Forces 13 101 14 [1,4,13,3,11,10,9,7,0,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376848 : Forces 13 101 14 [1,4,0,3,11,10,9,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step302910 : Forces 13 101 13 [1,4,0,3,11,10,9,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step376846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210452 : Forces 13 101 12 [1,4,0,3,11,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step302907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302909⟩, step302910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302911 : Forces 13 101 13 [1,4,0,3,0,10,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302912 : Forces 13 101 13 [1,4,12,3,0,10,9,7,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step376849 : Forces 13 101 14 [1,4,0,3,12,10,9,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376850 : Forces 13 101 14 [1,4,13,3,12,10,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step376851 : Forces 13 101 14 [1,4,0,3,12,10,9,7,11,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step302913 : Forces 13 101 13 [1,4,0,3,12,10,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step376849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302914 : Forces 13 101 13 [1,4,0,3,0,10,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step210453 : Forces 13 101 12 [1,4,0,3,0,10,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step302911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302912⟩, True.intro⟩, step302913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210454 : Forces 13 101 12 [1,4,0,3,0,10,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step134265 : Forces 13 101 11 [1,4,0,3,0,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step210450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210451⟩, True.intro⟩, step210452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210453⟩, step210454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210455 : Forces 13 101 12 [1,4,0,3,0,0,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210456 : Forces 13 101 12 [1,4,11,3,0,0,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step302915 : Forces 13 101 13 [1,4,0,3,11,0,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302916 : Forces 13 101 13 [1,4,12,3,11,0,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302917 : Forces 13 101 13 [1,4,0,3,11,12,9,7,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step376852 : Forces 13 101 14 [1,4,0,3,11,0,9,7,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step376853 : Forces 13 101 14 [1,4,13,3,11,0,9,7,10,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376854 : Forces 13 101 14 [1,4,0,3,11,13,9,7,10,12,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step302918 : Forces 13 101 13 [1,4,0,3,11,0,9,7,10,12,6,2] [] Required := by
  refine splitGap ?_ step376852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376853⟩, True.intro⟩, True.intro⟩, step376854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210457 : Forces 13 101 12 [1,4,0,3,11,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step302915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302916⟩, True.intro⟩, True.intro⟩, step302917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302919 : Forces 13 101 13 [1,4,0,3,0,11,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302920 : Forces 13 101 13 [1,4,12,3,0,11,9,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302921 : Forces 13 101 13 [1,4,0,3,12,11,9,7,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step302922 : Forces 13 101 13 [1,4,0,3,0,11,9,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step210458 : Forces 13 101 12 [1,4,0,3,0,11,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step302919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302920⟩, True.intro⟩, step302921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210459 : Forces 13 101 12 [1,4,0,3,0,0,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134266 : Forces 13 101 11 [1,4,0,3,0,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step210455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210456⟩, True.intro⟩, step210457⟩, step210458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134267 : Forces 13 101 11 [1,4,0,3,0,0,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step74453 : Forces 13 101 10 [1,4,0,3,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step134262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134263⟩, True.intro⟩, step134264⟩, step134265⟩, True.intro⟩, True.intro⟩, step134266⟩, step134267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134268 : Forces 13 101 11 [1,4,0,3,0,0,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step134269 : Forces 13 101 11 [1,4,10,3,0,0,0,7,9,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step210460 : Forces 13 101 12 [1,4,0,3,10,0,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step210461 : Forces 13 101 12 [1,4,11,3,10,0,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step302923 : Forces 13 101 13 [1,4,0,3,10,11,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302924 : Forces 13 101 13 [1,4,12,3,10,11,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step418103 : Forces 13 101 15 [1,4,0,3,10,11,12,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418104 : Forces 13 101 15 [1,4,14,3,10,11,12,7,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step418105 : Forces 13 101 15 [1,4,0,3,10,11,12,7,9,14,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step376855 : Forces 13 101 14 [1,4,0,3,10,11,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step418103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302925 : Forces 13 101 13 [1,4,0,3,10,11,12,7,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376855
  decide +kernel

theorem step302926 : Forces 13 101 13 [1,4,0,3,10,11,0,7,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step210462 : Forces 13 101 12 [1,4,0,3,10,11,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step302923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302925⟩, True.intro⟩, True.intro⟩, step302926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302927 : Forces 13 101 13 [1,4,0,3,10,0,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302928 : Forces 13 101 13 [1,4,12,3,10,0,11,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step418106 : Forces 13 101 15 [1,4,0,3,10,12,11,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step418107 : Forces 13 101 15 [1,4,14,3,10,12,11,7,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step418108 : Forces 13 101 15 [1,4,0,3,10,12,11,7,9,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376856 : Forces 13 101 14 [1,4,0,3,10,12,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step418106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302929 : Forces 13 101 13 [1,4,0,3,10,12,11,7,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step376856
  decide +kernel

theorem step302930 : Forces 13 101 13 [1,4,0,3,10,0,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step210463 : Forces 13 101 12 [1,4,0,3,10,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step302927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302928⟩, True.intro⟩, True.intro⟩, step302929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302931 : Forces 13 101 13 [1,4,0,3,10,0,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step302932 : Forces 13 101 13 [1,4,12,3,10,0,0,7,9,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step418109 : Forces 13 101 15 [1,4,0,3,10,12,0,7,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418110 : Forces 13 101 15 [1,4,14,3,10,12,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418111 : Forces 13 101 15 [1,4,0,3,10,12,14,7,9,11,6,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step376857 : Forces 13 101 14 [1,4,0,3,10,12,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step418109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302933 : Forces 13 101 13 [1,4,0,3,10,12,0,7,9,11,6,2] [] Required := by
  refine advance 3 5 ?_ step376857
  decide +kernel

theorem step302934 : Forces 13 101 13 [1,4,0,3,10,0,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step210464 : Forces 13 101 12 [1,4,0,3,10,0,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step302931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302932⟩, True.intro⟩, True.intro⟩, step302933⟩, step302934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134270 : Forces 13 101 11 [1,4,0,3,10,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step210460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210461⟩, True.intro⟩, True.intro⟩, step210462⟩, step210463⟩, True.intro⟩, True.intro⟩, step210464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210465 : Forces 13 101 12 [1,4,0,3,0,10,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210466 : Forces 13 101 12 [1,4,11,3,0,10,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step302935 : Forces 13 101 13 [1,4,0,3,11,10,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302936 : Forces 13 101 13 [1,4,12,3,11,10,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step376858 : Forces 13 101 14 [1,4,0,3,11,10,12,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376859 : Forces 13 101 14 [1,4,13,3,11,10,12,7,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step376860 : Forces 13 101 14 [1,4,0,3,11,10,12,7,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step302937 : Forces 13 101 13 [1,4,0,3,11,10,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step376858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302938 : Forces 13 101 13 [1,4,0,3,11,10,0,7,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step210467 : Forces 13 101 12 [1,4,0,3,11,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step302935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302937⟩, True.intro⟩, True.intro⟩, step302938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302939 : Forces 13 101 13 [1,4,0,3,0,10,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302940 : Forces 13 101 13 [1,4,12,3,0,10,11,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step376861 : Forces 13 101 14 [1,4,0,3,12,10,11,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376862 : Forces 13 101 14 [1,4,13,3,12,10,11,7,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step376863 : Forces 13 101 14 [1,4,0,3,12,10,11,7,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step302941 : Forces 13 101 13 [1,4,0,3,12,10,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step376861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302942 : Forces 13 101 13 [1,4,0,3,0,10,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step210468 : Forces 13 101 12 [1,4,0,3,0,10,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step302939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302940⟩, True.intro⟩, step302941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302943 : Forces 13 101 13 [1,4,0,3,0,10,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302944 : Forces 13 101 13 [1,4,12,3,0,10,0,7,9,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step376864 : Forces 13 101 14 [1,4,0,3,12,10,0,7,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376865 : Forces 13 101 14 [1,4,13,3,12,10,0,7,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376866 : Forces 13 101 14 [1,4,0,3,12,10,13,7,9,11,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step302945 : Forces 13 101 13 [1,4,0,3,12,10,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step376864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302946 : Forces 13 101 13 [1,4,0,3,0,10,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step210469 : Forces 13 101 12 [1,4,0,3,0,10,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step302943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302944⟩, True.intro⟩, step302945⟩, True.intro⟩, step302946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134271 : Forces 13 101 11 [1,4,0,3,0,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step210465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210466⟩, True.intro⟩, step210467⟩, True.intro⟩, step210468⟩, True.intro⟩, True.intro⟩, step210469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210470 : Forces 13 101 12 [1,4,0,3,0,0,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210471 : Forces 13 101 12 [1,4,11,3,0,0,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step302947 : Forces 13 101 13 [1,4,0,3,11,0,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302948 : Forces 13 101 13 [1,4,12,3,11,0,10,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302949 : Forces 13 101 13 [1,4,0,3,11,12,10,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step376867 : Forces 13 101 14 [1,4,0,3,11,0,10,7,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step376868 : Forces 13 101 14 [1,4,13,3,11,0,10,7,9,12,6,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step376869 : Forces 13 101 14 [1,4,0,3,11,13,10,7,9,12,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step302950 : Forces 13 101 13 [1,4,0,3,11,0,10,7,9,12,6,2] [] Required := by
  refine splitGap ?_ step376867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376868⟩, True.intro⟩, True.intro⟩, step376869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210472 : Forces 13 101 12 [1,4,0,3,11,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step302947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302948⟩, True.intro⟩, True.intro⟩, step302949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302951 : Forces 13 101 13 [1,4,0,3,0,11,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302952 : Forces 13 101 13 [1,4,12,3,0,11,10,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302953 : Forces 13 101 13 [1,4,0,3,12,11,10,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step302954 : Forces 13 101 13 [1,4,0,3,0,11,10,7,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step210473 : Forces 13 101 12 [1,4,0,3,0,11,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step302951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302952⟩, True.intro⟩, step302953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210474 : Forces 13 101 12 [1,4,0,3,0,0,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step134272 : Forces 13 101 11 [1,4,0,3,0,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step210470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210471⟩, True.intro⟩, step210472⟩, step210473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134273 : Forces 13 101 11 [1,4,0,3,0,0,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step74454 : Forces 13 101 10 [1,4,0,3,0,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step134268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134269⟩, True.intro⟩, step134270⟩, step134271⟩, step134272⟩, True.intro⟩, True.intro⟩, step134273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134274 : Forces 13 101 11 [1,4,0,3,0,0,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step134275 : Forces 13 101 11 [1,4,10,3,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step210475 : Forces 13 101 12 [1,4,0,3,10,0,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step210476 : Forces 13 101 12 [1,4,11,3,10,0,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302955 : Forces 13 101 13 [1,4,0,3,10,11,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302956 : Forces 13 101 13 [1,4,12,3,10,11,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step418112 : Forces 13 101 15 [1,4,0,3,10,11,12,7,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418113 : Forces 13 101 15 [1,4,14,3,10,11,12,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418114 : Forces 13 101 15 [1,4,0,3,10,11,12,7,14,9,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step376870 : Forces 13 101 14 [1,4,0,3,10,11,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step418112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302957 : Forces 13 101 13 [1,4,0,3,10,11,12,7,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376870
  decide +kernel

theorem step302958 : Forces 13 101 13 [1,4,0,3,10,11,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step210477 : Forces 13 101 12 [1,4,0,3,10,11,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step302955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302957⟩, True.intro⟩, step302958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302959 : Forces 13 101 13 [1,4,0,3,10,0,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302960 : Forces 13 101 13 [1,4,12,3,10,0,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step418115 : Forces 13 101 15 [1,4,0,3,10,12,11,7,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418116 : Forces 13 101 15 [1,4,14,3,10,12,11,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418117 : Forces 13 101 15 [1,4,0,3,10,12,11,7,14,9,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step376871 : Forces 13 101 14 [1,4,0,3,10,12,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step418115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302961 : Forces 13 101 13 [1,4,0,3,10,12,11,7,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376871
  decide +kernel

theorem step418118 : Forces 13 101 15 [1,4,0,3,10,0,11,7,12,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418119 : Forces 13 101 15 [1,4,14,3,10,0,11,7,12,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418120 : Forces 13 101 15 [1,4,0,3,10,14,11,7,12,9,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step376872 : Forces 13 101 14 [1,4,0,3,10,0,11,7,12,9,6,2] [] Required := by
  refine splitGap ?_ step418118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418119⟩, True.intro⟩, True.intro⟩, step418120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302962 : Forces 13 101 13 [1,4,0,3,10,0,11,7,12,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376872
  decide +kernel

theorem step210478 : Forces 13 101 12 [1,4,0,3,10,0,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step302959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302960⟩, True.intro⟩, True.intro⟩, step302961⟩, True.intro⟩, True.intro⟩, step302962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302963 : Forces 13 101 13 [1,4,0,3,10,0,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step302964 : Forces 13 101 13 [1,4,12,3,10,0,0,7,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step418121 : Forces 13 101 15 [1,4,0,3,10,12,0,7,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step418122 : Forces 13 101 15 [1,4,14,3,10,12,0,7,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418123 : Forces 13 101 15 [1,4,0,3,10,12,14,7,11,9,6,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step376873 : Forces 13 101 14 [1,4,0,3,10,12,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step418121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302965 : Forces 13 101 13 [1,4,0,3,10,12,0,7,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376873
  decide +kernel

theorem step418124 : Forces 13 101 15 [1,4,0,3,10,0,12,7,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418125 : Forces 13 101 15 [1,4,14,3,10,0,12,7,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418126 : Forces 13 101 15 [1,4,0,3,10,14,12,7,11,9,6,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step376874 : Forces 13 101 14 [1,4,0,3,10,0,12,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step418124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418125⟩, True.intro⟩, True.intro⟩, step418126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302966 : Forces 13 101 13 [1,4,0,3,10,0,12,7,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step376874
  decide +kernel

theorem step210479 : Forces 13 101 12 [1,4,0,3,10,0,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step302963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302964⟩, True.intro⟩, True.intro⟩, step302965⟩, step302966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134276 : Forces 13 101 11 [1,4,0,3,10,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step210475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210476⟩, True.intro⟩, True.intro⟩, step210477⟩, step210478⟩, True.intro⟩, step210479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210480 : Forces 13 101 12 [1,4,0,3,0,10,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210481 : Forces 13 101 12 [1,4,11,3,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302967 : Forces 13 101 13 [1,4,0,3,11,10,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302968 : Forces 13 101 13 [1,4,12,3,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step376875 : Forces 13 101 14 [1,4,0,3,11,10,12,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376876 : Forces 13 101 14 [1,4,13,3,11,10,12,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376877 : Forces 13 101 14 [1,4,0,3,11,10,12,7,13,9,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step302969 : Forces 13 101 13 [1,4,0,3,11,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step376875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302970 : Forces 13 101 13 [1,4,0,3,11,10,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step210482 : Forces 13 101 12 [1,4,0,3,11,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step302967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302969⟩, True.intro⟩, step302970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302971 : Forces 13 101 13 [1,4,0,3,0,10,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302972 : Forces 13 101 13 [1,4,12,3,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302973 : Forces 13 101 13 [1,4,0,3,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step302974 : Forces 13 101 13 [1,4,0,3,0,10,11,7,12,9,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step210483 : Forces 13 101 12 [1,4,0,3,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step302971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302972⟩, True.intro⟩, step302973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302975 : Forces 13 101 13 [1,4,0,3,0,10,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302976 : Forces 13 101 13 [1,4,12,3,0,10,0,7,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302977 : Forces 13 101 13 [1,4,0,3,12,10,0,7,11,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step376878 : Forces 13 101 14 [1,4,0,3,0,10,12,7,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376879 : Forces 13 101 14 [1,4,13,3,0,10,12,7,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376880 : Forces 13 101 14 [1,4,0,3,13,10,12,7,11,9,6,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step302978 : Forces 13 101 13 [1,4,0,3,0,10,12,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step376878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376879⟩, True.intro⟩, step376880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210484 : Forces 13 101 12 [1,4,0,3,0,10,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step302975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302976⟩, True.intro⟩, step302977⟩, True.intro⟩, step302978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134277 : Forces 13 101 11 [1,4,0,3,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step210480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210481⟩, True.intro⟩, step210482⟩, True.intro⟩, step210483⟩, True.intro⟩, step210484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134278 : Forces 13 101 11 [1,4,0,3,0,0,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step134279 : Forces 13 101 11 [1,4,0,3,0,0,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step74455 : Forces 13 101 10 [1,4,0,3,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step134274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134275⟩, True.intro⟩, step134276⟩, step134277⟩, step134278⟩, True.intro⟩, step134279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34881 : Forces 13 101 9 [1,4,0,3,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step74449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74450⟩, True.intro⟩, step74451⟩, step74452⟩, step74453⟩, True.intro⟩, step74454⟩, step74455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15513 : Forces 13 101 8 [1,4,0,3,0,0,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34881
  decide +kernel

end Pure13L101

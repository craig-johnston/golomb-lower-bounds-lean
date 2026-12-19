import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34823 : Forces 13 101 9 [1,4,0,3,0,0,0,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca69a239482c518828c2),(1,p 0xc98b50c5a49a689e314824418820c2),(1,p 0x64c5a89a279a29481c318818c2)] ?_
  decide +kernel

theorem step34824 : Forces 13 101 9 [1,4,8,3,0,0,0,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step34825 : Forces 13 101 9 [1,4,0,3,8,0,0,0,6,7,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x64c5a862d265544731439882c518828c2),(556,p 0x316b1e318c)] ?_
  decide +kernel

theorem step74349 : Forces 13 101 10 [1,4,0,3,0,8,0,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74350 : Forces 13 101 10 [1,4,9,3,0,8,0,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step74351 : Forces 13 101 10 [1,4,0,3,9,8,0,0,6,7,0,2] [] Required := by
  refine priced 17 [(1,p 0x3262d4316932a92730839439c834518828c2),(1,p 0x3262d431692a990730739439c82c418820c2)] ?_
  decide +kernel

theorem step74352 : Forces 13 101 10 [1,4,0,3,0,8,9,0,6,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74353 : Forces 13 101 10 [1,4,0,3,0,8,0,9,6,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134061 : Forces 13 101 11 [1,4,0,3,0,8,0,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134062 : Forces 13 101 11 [1,4,10,3,0,8,0,0,6,7,9,2] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step134063 : Forces 13 101 11 [1,4,0,3,10,8,0,0,6,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step134064 : Forces 13 101 11 [1,4,0,3,0,8,10,0,6,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step134065 : Forces 13 101 11 [1,4,0,3,0,8,0,10,6,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step74354 : Forces 13 101 10 [1,4,0,3,0,8,0,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step134061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134062⟩, True.intro⟩, step134063⟩, True.intro⟩, step134064⟩, step134065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34826 : Forces 13 101 9 [1,4,0,3,0,8,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step74349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74350⟩, True.intro⟩, step74351⟩, True.intro⟩, step74352⟩, step74353⟩, True.intro⟩, True.intro⟩, step74354⟩, True.intro⟩
  decide +kernel

theorem step34827 : Forces 13 101 9 [1,4,0,3,0,0,8,0,6,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step34828 : Forces 13 101 9 [1,4,0,3,0,0,0,8,6,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step34829 : Forces 13 101 9 [1,4,0,3,0,0,0,0,6,7,8,2] [] Required := by
  refine priced 10003 [(233,p 0xcaa99e39482c418820c2),(1395,p 0xaa679e314824418820c2),(698,p 0x89e6962948),(232,p 0x1e318c)] ?_
  decide +kernel

theorem step15498 : Forces 13 101 8 [1,4,0,3,0,0,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step34823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34824⟩, True.intro⟩, step34825⟩, step34826⟩, step34827⟩, step34828⟩, True.intro⟩, True.intro⟩, step34829⟩, True.intro⟩
  decide +kernel

theorem step34830 : Forces 13 101 9 [1,4,0,3,0,0,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step34831 : Forces 13 101 9 [1,4,8,3,0,0,0,0,6,0,7,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step134066 : Forces 13 101 11 [1,4,0,3,8,0,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step134067 : Forces 13 101 11 [1,4,10,3,8,0,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step302443 : Forces 13 101 13 [1,4,0,3,8,10,0,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step302444 : Forces 13 101 13 [1,4,12,3,8,10,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step376608 : Forces 13 101 14 [1,4,0,3,8,10,12,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376609 : Forces 13 101 14 [1,4,13,3,8,10,12,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step417975 : Forces 13 101 15 [1,4,0,3,8,10,12,13,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417976 : Forces 13 101 15 [1,4,14,3,8,10,12,13,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step417977 : Forces 13 101 15 [1,4,0,3,8,10,12,13,6,14,7,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step376610 : Forces 13 101 14 [1,4,0,3,8,10,12,13,6,0,7,2] [] Required := by
  refine splitGap ?_ step417975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376611 : Forces 13 101 14 [1,4,0,3,8,10,12,0,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step302445 : Forces 13 101 13 [1,4,0,3,8,10,12,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step376608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376610⟩, True.intro⟩, step376611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302446 : Forces 13 101 13 [1,4,0,3,8,10,0,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step302447 : Forces 13 101 13 [1,4,0,3,8,10,0,0,6,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step210102 : Forces 13 101 12 [1,4,0,3,8,10,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step302443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302445⟩, step302446⟩, True.intro⟩, step302447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134068 : Forces 13 101 11 [1,4,0,3,8,10,0,0,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step210102
  decide +kernel

theorem step302448 : Forces 13 101 13 [1,4,0,3,8,0,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302449 : Forces 13 101 13 [1,4,12,3,8,0,10,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step376612 : Forces 13 101 14 [1,4,0,3,8,12,10,0,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376613 : Forces 13 101 14 [1,4,13,3,8,12,10,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step376614 : Forces 13 101 14 [1,4,0,3,8,12,10,13,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step376615 : Forces 13 101 14 [1,4,0,3,8,12,10,0,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step302450 : Forces 13 101 13 [1,4,0,3,8,12,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step376612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376614⟩, True.intro⟩, step376615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376616 : Forces 13 101 14 [1,4,0,3,8,0,10,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376617 : Forces 13 101 14 [1,4,13,3,8,0,10,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step417978 : Forces 13 101 15 [1,4,0,3,8,13,10,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417979 : Forces 13 101 15 [1,4,14,3,8,13,10,12,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step417980 : Forces 13 101 15 [1,4,0,3,8,13,10,12,6,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step376618 : Forces 13 101 14 [1,4,0,3,8,13,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step417978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376619 : Forces 13 101 14 [1,4,0,3,8,0,10,12,6,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step302451 : Forces 13 101 13 [1,4,0,3,8,0,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step376616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376617⟩, True.intro⟩, True.intro⟩, step376618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302452 : Forces 13 101 13 [1,4,0,3,8,0,10,0,6,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step210103 : Forces 13 101 12 [1,4,0,3,8,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step302448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302449⟩, True.intro⟩, True.intro⟩, step302450⟩, True.intro⟩, step302451⟩, True.intro⟩, step302452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134069 : Forces 13 101 11 [1,4,0,3,8,0,10,0,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step210103
  decide +kernel

theorem step302453 : Forces 13 101 13 [1,4,0,3,8,0,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step302454 : Forces 13 101 13 [1,4,12,3,8,0,0,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step376620 : Forces 13 101 14 [1,4,0,3,8,12,0,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step376621 : Forces 13 101 14 [1,4,13,3,8,12,0,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step376622 : Forces 13 101 14 [1,4,0,3,8,12,13,10,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step376623 : Forces 13 101 14 [1,4,0,3,8,12,0,10,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step302455 : Forces 13 101 13 [1,4,0,3,8,12,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step376620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376622⟩, True.intro⟩, True.intro⟩, step376623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376624 : Forces 13 101 14 [1,4,0,3,8,0,12,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376625 : Forces 13 101 14 [1,4,13,3,8,0,12,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step417981 : Forces 13 101 15 [1,4,0,3,8,13,12,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417982 : Forces 13 101 15 [1,4,14,3,8,13,12,10,6,0,7,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step417983 : Forces 13 101 15 [1,4,0,3,8,13,12,10,6,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step376626 : Forces 13 101 14 [1,4,0,3,8,13,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step417981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376627 : Forces 13 101 14 [1,4,0,3,8,0,12,10,6,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step302456 : Forces 13 101 13 [1,4,0,3,8,0,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step376624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376625⟩, True.intro⟩, True.intro⟩, step376626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302457 : Forces 13 101 13 [1,4,0,3,8,0,0,10,6,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2)] ?_
  decide +kernel

theorem step210104 : Forces 13 101 12 [1,4,0,3,8,0,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step302453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302454⟩, True.intro⟩, True.intro⟩, step302455⟩, step302456⟩, True.intro⟩, True.intro⟩, step302457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134070 : Forces 13 101 11 [1,4,0,3,8,0,0,10,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step210104
  decide +kernel

theorem step134071 : Forces 13 101 11 [1,4,0,3,8,0,0,0,6,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step74355 : Forces 13 101 10 [1,4,0,3,8,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step134066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134067⟩, True.intro⟩, True.intro⟩, step134068⟩, step134069⟩, step134070⟩, True.intro⟩, step134071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34832 : Forces 13 101 9 [1,4,0,3,8,0,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74355
  decide +kernel

theorem step134072 : Forces 13 101 11 [1,4,0,3,0,8,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134073 : Forces 13 101 11 [1,4,10,3,0,8,0,0,6,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step210105 : Forces 13 101 12 [1,4,0,3,10,8,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step210106 : Forces 13 101 12 [1,4,11,3,10,8,0,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step302458 : Forces 13 101 13 [1,4,0,3,10,8,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302459 : Forces 13 101 13 [1,4,12,3,10,8,11,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step302460 : Forces 13 101 13 [1,4,0,3,10,8,11,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step302461 : Forces 13 101 13 [1,4,0,3,10,8,11,0,6,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step210107 : Forces 13 101 12 [1,4,0,3,10,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step302458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302460⟩, True.intro⟩, step302461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302462 : Forces 13 101 13 [1,4,0,3,10,8,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302463 : Forces 13 101 13 [1,4,12,3,10,8,0,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step417984 : Forces 13 101 15 [1,4,0,3,10,8,12,11,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417985 : Forces 13 101 15 [1,4,14,3,10,8,12,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step417986 : Forces 13 101 15 [1,4,0,3,10,8,12,11,6,14,7,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step376628 : Forces 13 101 14 [1,4,0,3,10,8,12,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step417984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302464 : Forces 13 101 13 [1,4,0,3,10,8,12,11,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step376628
  decide +kernel

theorem step302465 : Forces 13 101 13 [1,4,0,3,10,8,0,11,6,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step210108 : Forces 13 101 12 [1,4,0,3,10,8,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step302462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302464⟩, True.intro⟩, True.intro⟩, step302465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210109 : Forces 13 101 12 [1,4,0,3,10,8,0,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step134074 : Forces 13 101 11 [1,4,0,3,10,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step210105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210107⟩, step210108⟩, True.intro⟩, step210109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210110 : Forces 13 101 12 [1,4,0,3,0,8,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210111 : Forces 13 101 12 [1,4,11,3,0,8,10,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step302466 : Forces 13 101 13 [1,4,0,3,11,8,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302467 : Forces 13 101 13 [1,4,12,3,11,8,10,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step302468 : Forces 13 101 13 [1,4,0,3,11,8,10,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step302469 : Forces 13 101 13 [1,4,0,3,11,8,10,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step210112 : Forces 13 101 12 [1,4,0,3,11,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step302466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302468⟩, True.intro⟩, step302469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302470 : Forces 13 101 13 [1,4,0,3,0,8,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302471 : Forces 13 101 13 [1,4,12,3,0,8,10,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step376629 : Forces 13 101 14 [1,4,0,3,12,8,10,11,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376630 : Forces 13 101 14 [1,4,13,3,12,8,10,11,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step376631 : Forces 13 101 14 [1,4,0,3,12,8,10,11,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step302472 : Forces 13 101 13 [1,4,0,3,12,8,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step376629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302473 : Forces 13 101 13 [1,4,0,3,0,8,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step210113 : Forces 13 101 12 [1,4,0,3,0,8,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step302470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302471⟩, True.intro⟩, step302472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210114 : Forces 13 101 12 [1,4,0,3,0,8,10,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step134075 : Forces 13 101 11 [1,4,0,3,0,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step210110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210111⟩, True.intro⟩, step210112⟩, True.intro⟩, True.intro⟩, step210113⟩, True.intro⟩, step210114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210115 : Forces 13 101 12 [1,4,0,3,0,8,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210116 : Forces 13 101 12 [1,4,11,3,0,8,0,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step302474 : Forces 13 101 13 [1,4,0,3,11,8,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302475 : Forces 13 101 13 [1,4,12,3,11,8,0,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302476 : Forces 13 101 13 [1,4,0,3,11,8,12,10,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step302477 : Forces 13 101 13 [1,4,0,3,11,8,0,10,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step210117 : Forces 13 101 12 [1,4,0,3,11,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step302474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302476⟩, True.intro⟩, True.intro⟩, step302477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302478 : Forces 13 101 13 [1,4,0,3,0,8,11,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302479 : Forces 13 101 13 [1,4,12,3,0,8,11,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step376632 : Forces 13 101 14 [1,4,0,3,12,8,11,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376633 : Forces 13 101 14 [1,4,13,3,12,8,11,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step376634 : Forces 13 101 14 [1,4,0,3,12,8,11,10,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step302480 : Forces 13 101 13 [1,4,0,3,12,8,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step376632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302481 : Forces 13 101 13 [1,4,0,3,0,8,11,10,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step210118 : Forces 13 101 12 [1,4,0,3,0,8,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step302478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302479⟩, True.intro⟩, step302480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302482 : Forces 13 101 13 [1,4,0,3,0,8,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302483 : Forces 13 101 13 [1,4,12,3,0,8,0,10,6,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302484 : Forces 13 101 13 [1,4,0,3,12,8,0,10,6,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step302485 : Forces 13 101 13 [1,4,0,3,0,8,12,10,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step210119 : Forces 13 101 12 [1,4,0,3,0,8,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step302482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302483⟩, True.intro⟩, step302484⟩, True.intro⟩, step302485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134076 : Forces 13 101 11 [1,4,0,3,0,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step210115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210116⟩, True.intro⟩, step210117⟩, True.intro⟩, step210118⟩, True.intro⟩, True.intro⟩, step210119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210120 : Forces 13 101 12 [1,4,0,3,0,8,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210121 : Forces 13 101 12 [1,4,11,3,0,8,0,0,6,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step210122 : Forces 13 101 12 [1,4,0,3,11,8,0,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step210123 : Forces 13 101 12 [1,4,0,3,0,8,11,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step210124 : Forces 13 101 12 [1,4,0,3,0,8,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134077 : Forces 13 101 11 [1,4,0,3,0,8,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step210120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210121⟩, True.intro⟩, step210122⟩, True.intro⟩, step210123⟩, step210124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74356 : Forces 13 101 10 [1,4,0,3,0,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step134072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134073⟩, True.intro⟩, step134074⟩, True.intro⟩, step134075⟩, step134076⟩, True.intro⟩, step134077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34833 : Forces 13 101 9 [1,4,0,3,0,8,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74356
  decide +kernel

theorem step134078 : Forces 13 101 11 [1,4,0,3,0,0,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134079 : Forces 13 101 11 [1,4,10,3,0,0,8,0,6,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e44f18a40a51852882942),(5,p 0x3252924c941c79a2948),(1,p 0x52944c841c7962948)] ?_
  decide +kernel

theorem step210125 : Forces 13 101 12 [1,4,0,3,10,0,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210126 : Forces 13 101 12 [1,4,11,3,10,0,8,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step302486 : Forces 13 101 13 [1,4,0,3,10,11,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302487 : Forces 13 101 13 [1,4,12,3,10,11,8,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step417987 : Forces 13 101 15 [1,4,0,3,10,11,8,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step417988 : Forces 13 101 15 [1,4,14,3,10,11,8,12,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step417989 : Forces 13 101 15 [1,4,0,3,10,11,8,12,6,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step376635 : Forces 13 101 14 [1,4,0,3,10,11,8,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step417987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302488 : Forces 13 101 13 [1,4,0,3,10,11,8,12,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step376635
  decide +kernel

theorem step302489 : Forces 13 101 13 [1,4,0,3,10,11,8,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step210127 : Forces 13 101 12 [1,4,0,3,10,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step302486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302488⟩, True.intro⟩, step302489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302490 : Forces 13 101 13 [1,4,0,3,10,0,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302491 : Forces 13 101 13 [1,4,12,3,10,0,8,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302492 : Forces 13 101 13 [1,4,0,3,10,12,8,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302493 : Forces 13 101 13 [1,4,0,3,10,0,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step210128 : Forces 13 101 12 [1,4,0,3,10,0,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step302490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302491⟩, True.intro⟩, True.intro⟩, step302492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302494 : Forces 13 101 13 [1,4,0,3,10,0,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302495 : Forces 13 101 13 [1,4,12,3,10,0,8,0,6,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302496 : Forces 13 101 13 [1,4,0,3,10,12,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step302497 : Forces 13 101 13 [1,4,0,3,10,0,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step210129 : Forces 13 101 12 [1,4,0,3,10,0,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step302494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302495⟩, True.intro⟩, True.intro⟩, step302496⟩, True.intro⟩, step302497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134080 : Forces 13 101 11 [1,4,0,3,10,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step210125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210126⟩, True.intro⟩, True.intro⟩, step210127⟩, True.intro⟩, step210128⟩, True.intro⟩, step210129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210130 : Forces 13 101 12 [1,4,0,3,0,10,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210131 : Forces 13 101 12 [1,4,11,3,0,10,8,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step302498 : Forces 13 101 13 [1,4,0,3,11,10,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302499 : Forces 13 101 13 [1,4,12,3,11,10,8,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step302500 : Forces 13 101 13 [1,4,0,3,11,10,8,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step302501 : Forces 13 101 13 [1,4,0,3,11,10,8,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step210132 : Forces 13 101 12 [1,4,0,3,11,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step302498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302500⟩, True.intro⟩, step302501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302502 : Forces 13 101 13 [1,4,0,3,0,10,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302503 : Forces 13 101 13 [1,4,12,3,0,10,8,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302504 : Forces 13 101 13 [1,4,0,3,12,10,8,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302505 : Forces 13 101 13 [1,4,0,3,0,10,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step210133 : Forces 13 101 12 [1,4,0,3,0,10,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step302502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302503⟩, True.intro⟩, step302504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210134 : Forces 13 101 12 [1,4,0,3,0,10,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step134081 : Forces 13 101 11 [1,4,0,3,0,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step210130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210131⟩, True.intro⟩, step210132⟩, True.intro⟩, True.intro⟩, step210133⟩, True.intro⟩, step210134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210135 : Forces 13 101 12 [1,4,0,3,0,0,8,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210136 : Forces 13 101 12 [1,4,11,3,0,0,8,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step302506 : Forces 13 101 13 [1,4,0,3,11,0,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302507 : Forces 13 101 13 [1,4,12,3,11,0,8,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step376636 : Forces 13 101 14 [1,4,0,3,11,12,8,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376637 : Forces 13 101 14 [1,4,13,3,11,12,8,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step376638 : Forces 13 101 14 [1,4,0,3,11,12,8,10,6,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step302508 : Forces 13 101 13 [1,4,0,3,11,12,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step376636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302509 : Forces 13 101 13 [1,4,0,3,11,0,8,10,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step210137 : Forces 13 101 12 [1,4,0,3,11,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step302506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302507⟩, True.intro⟩, True.intro⟩, step302508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302510 : Forces 13 101 13 [1,4,0,3,0,11,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302511 : Forces 13 101 13 [1,4,12,3,0,11,8,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step376639 : Forces 13 101 14 [1,4,0,3,12,11,8,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376640 : Forces 13 101 14 [1,4,13,3,12,11,8,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step376641 : Forces 13 101 14 [1,4,0,3,12,11,8,10,6,13,7,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step302512 : Forces 13 101 13 [1,4,0,3,12,11,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step376639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302513 : Forces 13 101 13 [1,4,0,3,0,11,8,10,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step210138 : Forces 13 101 12 [1,4,0,3,0,11,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step302510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302511⟩, True.intro⟩, step302512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210139 : Forces 13 101 12 [1,4,0,3,0,0,8,10,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step134082 : Forces 13 101 11 [1,4,0,3,0,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step210135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210136⟩, True.intro⟩, step210137⟩, step210138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210140 : Forces 13 101 12 [1,4,0,3,0,0,8,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210141 : Forces 13 101 12 [1,4,11,3,0,0,8,0,6,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step302514 : Forces 13 101 13 [1,4,0,3,11,0,8,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302515 : Forces 13 101 13 [1,4,12,3,11,0,8,0,6,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302516 : Forces 13 101 13 [1,4,0,3,11,12,8,0,6,10,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step302517 : Forces 13 101 13 [1,4,0,3,11,0,8,12,6,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step210142 : Forces 13 101 12 [1,4,0,3,11,0,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step302514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302515⟩, True.intro⟩, True.intro⟩, step302516⟩, True.intro⟩, step302517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210143 : Forces 13 101 12 [1,4,0,3,0,11,8,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step210144 : Forces 13 101 12 [1,4,0,3,0,0,8,11,6,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step134083 : Forces 13 101 11 [1,4,0,3,0,0,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step210140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210141⟩, True.intro⟩, step210142⟩, step210143⟩, True.intro⟩, step210144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74357 : Forces 13 101 10 [1,4,0,3,0,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step134078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134079⟩, True.intro⟩, step134080⟩, step134081⟩, True.intro⟩, step134082⟩, True.intro⟩, step134083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34834 : Forces 13 101 9 [1,4,0,3,0,0,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74357
  decide +kernel

theorem step134084 : Forces 13 101 11 [1,4,0,3,0,0,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step134085 : Forces 13 101 11 [1,4,10,3,0,0,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step210145 : Forces 13 101 12 [1,4,0,3,10,0,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step210146 : Forces 13 101 12 [1,4,11,3,10,0,0,8,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step302518 : Forces 13 101 13 [1,4,0,3,10,11,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302519 : Forces 13 101 13 [1,4,12,3,10,11,0,8,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step302520 : Forces 13 101 13 [1,4,0,3,10,11,12,8,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step302521 : Forces 13 101 13 [1,4,0,3,10,11,0,8,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step210147 : Forces 13 101 12 [1,4,0,3,10,11,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step302518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302520⟩, True.intro⟩, True.intro⟩, step302521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302522 : Forces 13 101 13 [1,4,0,3,10,0,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302523 : Forces 13 101 13 [1,4,12,3,10,0,11,8,6,0,7,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step302524 : Forces 13 101 13 [1,4,0,3,10,12,11,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302525 : Forces 13 101 13 [1,4,0,3,10,0,11,8,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step210148 : Forces 13 101 12 [1,4,0,3,10,0,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step302522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302523⟩, True.intro⟩, True.intro⟩, step302524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210149 : Forces 13 101 12 [1,4,0,3,10,0,0,8,6,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step134086 : Forces 13 101 11 [1,4,0,3,10,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step210145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210146⟩, True.intro⟩, True.intro⟩, step210147⟩, step210148⟩, True.intro⟩, True.intro⟩, step210149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210150 : Forces 13 101 12 [1,4,0,3,0,10,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210151 : Forces 13 101 12 [1,4,11,3,0,10,0,8,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step210152 : Forces 13 101 12 [1,4,0,3,11,10,0,8,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step302526 : Forces 13 101 13 [1,4,0,3,0,10,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302527 : Forces 13 101 13 [1,4,12,3,0,10,11,8,6,0,7,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step302528 : Forces 13 101 13 [1,4,0,3,12,10,11,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302529 : Forces 13 101 13 [1,4,0,3,0,10,11,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step210153 : Forces 13 101 12 [1,4,0,3,0,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step302526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302527⟩, True.intro⟩, step302528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210154 : Forces 13 101 12 [1,4,0,3,0,10,0,8,6,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x1524e61e39482c518828c2)] ?_
  decide +kernel

theorem step134087 : Forces 13 101 11 [1,4,0,3,0,10,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step210150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210151⟩, True.intro⟩, step210152⟩, True.intro⟩, step210153⟩, True.intro⟩, True.intro⟩, step210154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210155 : Forces 13 101 12 [1,4,0,3,0,0,10,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210156 : Forces 13 101 12 [1,4,11,3,0,0,10,8,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step210157 : Forces 13 101 12 [1,4,0,3,11,0,10,8,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step302530 : Forces 13 101 13 [1,4,0,3,0,11,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302531 : Forces 13 101 13 [1,4,12,3,0,11,10,8,6,0,7,2] [] Required := by
  refine priced 10001 [(1429,p 0x192949162948),(2857,p 0x294a162948),(1428,p 0xa528294a)] ?_
  decide +kernel

theorem step376642 : Forces 13 101 14 [1,4,0,3,12,11,10,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step376643 : Forces 13 101 14 [1,4,13,3,12,11,10,8,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step376644 : Forces 13 101 14 [1,4,0,3,12,11,10,8,6,13,7,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step302532 : Forces 13 101 13 [1,4,0,3,12,11,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step376642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302533 : Forces 13 101 13 [1,4,0,3,0,11,10,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step210158 : Forces 13 101 12 [1,4,0,3,0,11,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step302530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302531⟩, True.intro⟩, step302532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210159 : Forces 13 101 12 [1,4,0,3,0,0,10,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step134088 : Forces 13 101 11 [1,4,0,3,0,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step210155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210156⟩, True.intro⟩, step210157⟩, step210158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134089 : Forces 13 101 11 [1,4,0,3,0,0,0,8,6,10,7,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step74358 : Forces 13 101 10 [1,4,0,3,0,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step134084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134085⟩, True.intro⟩, step134086⟩, step134087⟩, step134088⟩, True.intro⟩, True.intro⟩, step134089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34835 : Forces 13 101 9 [1,4,0,3,0,0,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74358
  decide +kernel

theorem step134090 : Forces 13 101 11 [1,4,0,3,0,0,0,0,6,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step134091 : Forces 13 101 11 [1,4,10,3,0,0,0,0,6,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step134092 : Forces 13 101 11 [1,4,0,3,10,0,0,0,6,8,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x5513c6314318824418820c2),(3333,p 0x89e318c)] ?_
  decide +kernel

theorem step210160 : Forces 13 101 12 [1,4,0,3,0,10,0,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210161 : Forces 13 101 12 [1,4,11,3,0,10,0,0,6,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step210162 : Forces 13 101 12 [1,4,0,3,11,10,0,0,6,8,7,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step210163 : Forces 13 101 12 [1,4,0,3,0,10,11,0,6,8,7,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step210164 : Forces 13 101 12 [1,4,0,3,0,10,0,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step134093 : Forces 13 101 11 [1,4,0,3,0,10,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step210160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210161⟩, True.intro⟩, step210162⟩, True.intro⟩, step210163⟩, step210164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134094 : Forces 13 101 11 [1,4,0,3,0,0,10,0,6,8,7,2] [] Required := by
  refine priced 10000 [(526,p 0x64a41c89e39482c418820c2),(1053,p 0x54941c79e314824418820c2),(1053,p 0x1a294a)] ?_
  decide +kernel

theorem step134095 : Forces 13 101 11 [1,4,0,3,0,0,0,10,6,8,7,2] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step74359 : Forces 13 101 10 [1,4,0,3,0,0,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step134090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134091⟩, True.intro⟩, step134092⟩, step134093⟩, step134094⟩, step134095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34836 : Forces 13 101 9 [1,4,0,3,0,0,0,0,6,8,7,2] [] Required := by
  refine advance 10 12 ?_ step74359
  decide +kernel

theorem step15499 : Forces 13 101 8 [1,4,0,3,0,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step34830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34831⟩, True.intro⟩, step34832⟩, step34833⟩, step34834⟩, step34835⟩, True.intro⟩, step34836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15500 : Forces 13 101 8 [1,4,0,3,0,0,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step15501 : Forces 13 101 8 [1,4,7,3,0,0,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0xc98b51965755320a41051862883142),(104,p 0xc98b5196575531ca40e51862883142),(48,p 0xc98b5196575511ca40e51862883142),(19,p 0xc98b5196574511ca40e51852882942),(200,p 0xc98b51965745118a40c51852882942),(200,p 0xc98b51965545118a40c51852882942),(19,p 0xc98b5195d545118a40c51852882942),(19,p 0xc98b5195d144f18a40a51852882942),(57,p 0x3262d46574513c52902946),(38,p 0x3262d46554513c52902946),(19,p 0x3262d45554513452902946),(915,p 0x64c5a8aa289e314a)] ?_
  decide +kernel

theorem step34837 : Forces 13 101 9 [1,4,0,3,7,0,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step34838 : Forces 13 101 9 [1,4,8,3,7,0,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step34839 : Forces 13 101 9 [1,4,0,3,7,8,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(455,p 0x64c5a8cb2a92730839441c834618830c2),(454,p 0x64c5a8caa990730739439c834518828c2),(1818,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step34840 : Forces 13 101 9 [1,4,0,3,7,0,8,0,0,6,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e44831439882c518828c2),(277,p 0x64c5a8caa4a0e44831439882c518828c2),(278,p 0x64c5a8caa4a0e44731439882c518828c2),(1111,p 0x62d64c8420318c),(278,p 0x18b588420318c)] ?_
  decide +kernel

theorem step34841 : Forces 13 101 9 [1,4,0,3,7,0,0,8,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step34842 : Forces 13 101 9 [1,4,0,3,7,0,0,0,8,6,0,2] [] Required := by
  refine priced 9998 [(119,p 0x64c5a862d2655549314418834618830c2),(833,p 0x64c5a862d265544731439882c518828c2),(119,p 0x64c5a862d255544731439882c518828c2),(834,p 0x316b1e318c)] ?_
  decide +kernel

theorem step34843 : Forces 13 101 9 [1,4,0,3,7,0,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step15502 : Forces 13 101 8 [1,4,0,3,7,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step34837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34838⟩, True.intro⟩, True.intro⟩, step34839⟩, step34840⟩, step34841⟩, step34842⟩, True.intro⟩, step34843⟩, True.intro⟩
  decide +kernel

end Pure13L101

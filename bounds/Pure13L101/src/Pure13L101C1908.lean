import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94703 : Forces 13 101 10 [3,1,0,0,5,0,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94704 : Forces 13 101 10 [3,1,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step158996 : Forces 13 101 11 [3,1,0,9,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step158997 : Forces 13 101 11 [3,1,10,9,5,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step242864 : Forces 13 101 12 [3,1,0,9,5,10,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step242865 : Forces 13 101 12 [3,1,11,9,5,10,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step338535 : Forces 13 101 13 [3,1,0,9,5,10,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338536 : Forces 13 101 13 [3,1,12,9,5,10,7,11,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step398177 : Forces 13 101 14 [3,1,0,9,5,10,7,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398178 : Forces 13 101 14 [3,1,13,9,5,10,7,11,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step398179 : Forces 13 101 14 [3,1,0,9,5,10,7,11,12,13,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step338537 : Forces 13 101 13 [3,1,0,9,5,10,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step398177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338538 : Forces 13 101 13 [3,1,0,9,5,10,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242866 : Forces 13 101 12 [3,1,0,9,5,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step338535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338537⟩, step338538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338539 : Forces 13 101 13 [3,1,0,9,5,10,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338540 : Forces 13 101 13 [3,1,12,9,5,10,7,0,11,0,6,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step398180 : Forces 13 101 14 [3,1,0,9,5,10,7,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398181 : Forces 13 101 14 [3,1,13,9,5,10,7,12,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step398182 : Forces 13 101 14 [3,1,0,9,5,10,7,12,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338541 : Forces 13 101 13 [3,1,0,9,5,10,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step398180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338542 : Forces 13 101 13 [3,1,0,9,5,10,7,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step242867 : Forces 13 101 12 [3,1,0,9,5,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step338539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338541⟩, True.intro⟩, step338542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242868 : Forces 13 101 12 [3,1,0,9,5,10,7,0,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158998 : Forces 13 101 11 [3,1,0,9,5,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step242864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242866⟩, step242867⟩, step242868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242869 : Forces 13 101 12 [3,1,0,9,5,0,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242870 : Forces 13 101 12 [3,1,11,9,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step338543 : Forces 13 101 13 [3,1,0,9,5,11,7,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338544 : Forces 13 101 13 [3,1,12,9,5,11,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step398183 : Forces 13 101 14 [3,1,0,9,5,11,7,10,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398184 : Forces 13 101 14 [3,1,13,9,5,11,7,10,12,0,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step398185 : Forces 13 101 14 [3,1,0,9,5,11,7,10,12,13,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step338545 : Forces 13 101 13 [3,1,0,9,5,11,7,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step398183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338546 : Forces 13 101 13 [3,1,0,9,5,11,7,10,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242871 : Forces 13 101 12 [3,1,0,9,5,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step338543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338545⟩, step338546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338547 : Forces 13 101 13 [3,1,0,9,5,0,7,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338548 : Forces 13 101 13 [3,1,12,9,5,0,7,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step338549 : Forces 13 101 13 [3,1,0,9,5,12,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step398186 : Forces 13 101 14 [3,1,0,9,5,0,7,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step398187 : Forces 13 101 14 [3,1,13,9,5,0,7,10,11,12,6,2] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step398188 : Forces 13 101 14 [3,1,0,9,5,13,7,10,11,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step338550 : Forces 13 101 13 [3,1,0,9,5,0,7,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step398186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398187⟩, True.intro⟩, True.intro⟩, step398188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242872 : Forces 13 101 12 [3,1,0,9,5,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step338547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338548⟩, True.intro⟩, True.intro⟩, step338549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242873 : Forces 13 101 12 [3,1,0,9,5,0,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step158999 : Forces 13 101 11 [3,1,0,9,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step242869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242870⟩, True.intro⟩, True.intro⟩, step242871⟩, True.intro⟩, True.intro⟩, step242872⟩, step242873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242874 : Forces 13 101 12 [3,1,0,9,5,0,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242875 : Forces 13 101 12 [3,1,11,9,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step338551 : Forces 13 101 13 [3,1,0,9,5,11,7,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338552 : Forces 13 101 13 [3,1,12,9,5,11,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step398189 : Forces 13 101 14 [3,1,0,9,5,11,7,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398190 : Forces 13 101 14 [3,1,13,9,5,11,7,12,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step398191 : Forces 13 101 14 [3,1,0,9,5,11,7,12,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338553 : Forces 13 101 13 [3,1,0,9,5,11,7,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step398189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338554 : Forces 13 101 13 [3,1,0,9,5,11,7,0,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242876 : Forces 13 101 12 [3,1,0,9,5,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step338551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338553⟩, True.intro⟩, step338554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338555 : Forces 13 101 13 [3,1,0,9,5,0,7,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338556 : Forces 13 101 13 [3,1,12,9,5,0,7,11,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step398192 : Forces 13 101 14 [3,1,0,9,5,12,7,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398193 : Forces 13 101 14 [3,1,13,9,5,12,7,11,10,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step398194 : Forces 13 101 14 [3,1,0,9,5,12,7,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338557 : Forces 13 101 13 [3,1,0,9,5,12,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step398192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338558 : Forces 13 101 13 [3,1,0,9,5,0,7,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242877 : Forces 13 101 12 [3,1,0,9,5,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step338555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338556⟩, True.intro⟩, True.intro⟩, step338557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338559 : Forces 13 101 13 [3,1,0,9,5,0,7,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338560 : Forces 13 101 13 [3,1,12,9,5,0,7,0,10,11,6,2] [] Required := by
  refine collision 1 5 8 11 27 ?_
  decide +kernel

theorem step338561 : Forces 13 101 13 [3,1,0,9,5,12,7,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step338562 : Forces 13 101 13 [3,1,0,9,5,0,7,12,10,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step242878 : Forces 13 101 12 [3,1,0,9,5,0,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step338559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338560⟩, True.intro⟩, True.intro⟩, step338561⟩, True.intro⟩, step338562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159000 : Forces 13 101 11 [3,1,0,9,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step242874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242875⟩, True.intro⟩, True.intro⟩, step242876⟩, True.intro⟩, step242877⟩, True.intro⟩, step242878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242879 : Forces 13 101 12 [3,1,0,9,5,0,7,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242880 : Forces 13 101 12 [3,1,11,9,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step242881 : Forces 13 101 12 [3,1,0,9,5,11,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step242882 : Forces 13 101 12 [3,1,0,9,5,0,7,11,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step338563 : Forces 13 101 13 [3,1,0,9,5,0,7,0,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338564 : Forces 13 101 13 [3,1,12,9,5,0,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step398195 : Forces 13 101 14 [3,1,0,9,5,12,7,0,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step398196 : Forces 13 101 14 [3,1,13,9,5,12,7,0,11,10,6,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step398197 : Forces 13 101 14 [3,1,0,9,5,12,7,13,11,10,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step338565 : Forces 13 101 13 [3,1,0,9,5,12,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step398195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398198 : Forces 13 101 14 [3,1,0,9,5,0,7,12,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step398199 : Forces 13 101 14 [3,1,13,9,5,0,7,12,11,10,6,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step398200 : Forces 13 101 14 [3,1,0,9,5,13,7,12,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step338566 : Forces 13 101 13 [3,1,0,9,5,0,7,12,11,10,6,2] [] Required := by
  refine splitGap ?_ step398198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398199⟩, True.intro⟩, True.intro⟩, step398200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242883 : Forces 13 101 12 [3,1,0,9,5,0,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step338563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338564⟩, True.intro⟩, True.intro⟩, step338565⟩, True.intro⟩, step338566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159001 : Forces 13 101 11 [3,1,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step242879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242880⟩, True.intro⟩, True.intro⟩, step242881⟩, True.intro⟩, step242882⟩, step242883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94705 : Forces 13 101 10 [3,1,0,9,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step158996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158997⟩, True.intro⟩, True.intro⟩, step158998⟩, True.intro⟩, step158999⟩, step159000⟩, step159001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159002 : Forces 13 101 11 [3,1,0,0,5,9,7,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step159003 : Forces 13 101 11 [3,1,10,0,5,9,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step242884 : Forces 13 101 12 [3,1,0,10,5,9,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step242885 : Forces 13 101 12 [3,1,11,10,5,9,7,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step338567 : Forces 13 101 13 [3,1,0,10,5,9,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338568 : Forces 13 101 13 [3,1,12,10,5,9,7,11,0,0,6,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step398201 : Forces 13 101 14 [3,1,0,10,5,9,7,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398202 : Forces 13 101 14 [3,1,13,10,5,9,7,11,12,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step398203 : Forces 13 101 14 [3,1,0,10,5,9,7,11,12,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step338569 : Forces 13 101 13 [3,1,0,10,5,9,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step398201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338570 : Forces 13 101 13 [3,1,0,10,5,9,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242886 : Forces 13 101 12 [3,1,0,10,5,9,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step338567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338569⟩, step338570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338571 : Forces 13 101 13 [3,1,0,10,5,9,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338572 : Forces 13 101 13 [3,1,12,10,5,9,7,0,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step398204 : Forces 13 101 14 [3,1,0,10,5,9,7,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398205 : Forces 13 101 14 [3,1,13,10,5,9,7,12,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step398206 : Forces 13 101 14 [3,1,0,10,5,9,7,12,11,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step338573 : Forces 13 101 13 [3,1,0,10,5,9,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step398204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338574 : Forces 13 101 13 [3,1,0,10,5,9,7,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step242887 : Forces 13 101 12 [3,1,0,10,5,9,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step338571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338573⟩, True.intro⟩, step338574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338575 : Forces 13 101 13 [3,1,0,10,5,9,7,0,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step338576 : Forces 13 101 13 [3,1,12,10,5,9,7,0,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step338577 : Forces 13 101 13 [3,1,0,10,5,9,7,12,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step338578 : Forces 13 101 13 [3,1,0,10,5,9,7,0,12,11,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step242888 : Forces 13 101 12 [3,1,0,10,5,9,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step338575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338577⟩, step338578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159004 : Forces 13 101 11 [3,1,0,10,5,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step242884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242886⟩, step242887⟩, step242888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242889 : Forces 13 101 12 [3,1,0,0,5,9,7,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242890 : Forces 13 101 12 [3,1,11,0,5,9,7,10,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x154c94a02908)] ?_
  decide +kernel

theorem step242891 : Forces 13 101 12 [3,1,0,11,5,9,7,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step242892 : Forces 13 101 12 [3,1,0,0,5,9,7,10,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step242893 : Forces 13 101 12 [3,1,0,0,5,9,7,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step159005 : Forces 13 101 11 [3,1,0,0,5,9,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step242889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242890⟩, step242891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242892⟩, step242893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242894 : Forces 13 101 12 [3,1,0,0,5,9,7,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242895 : Forces 13 101 12 [3,1,11,0,5,9,7,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step242896 : Forces 13 101 12 [3,1,0,11,5,9,7,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step242897 : Forces 13 101 12 [3,1,0,0,5,9,7,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step242898 : Forces 13 101 12 [3,1,0,0,5,9,7,0,10,11,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step159006 : Forces 13 101 11 [3,1,0,0,5,9,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step242894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242895⟩, step242896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242897⟩, True.intro⟩, step242898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159007 : Forces 13 101 11 [3,1,0,0,5,9,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step94706 : Forces 13 101 10 [3,1,0,0,5,9,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step159002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159003⟩, step159004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159005⟩, step159006⟩, step159007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159008 : Forces 13 101 11 [3,1,0,0,5,0,7,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step338579 : Forces 13 101 13 [3,1,10,0,5,0,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step338580 : Forces 13 101 13 [3,1,10,12,5,0,7,9,0,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4473143988)] ?_
  decide +kernel

theorem step338581 : Forces 13 101 13 [3,1,10,0,5,12,7,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step398207 : Forces 13 101 14 [3,1,10,0,5,0,7,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step398208 : Forces 13 101 14 [3,1,10,13,5,0,7,9,12,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step443515 : Forces 13 101 16 [3,1,10,0,5,13,7,9,12,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443516 : Forces 13 101 16 [3,1,10,15,5,13,7,9,12,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step443517 : Forces 13 101 16 [3,1,10,0,5,13,7,9,12,15,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step429912 : Forces 13 101 15 [3,1,10,0,5,13,7,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step443515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398209 : Forces 13 101 14 [3,1,10,0,5,13,7,9,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step429912
  decide +kernel

theorem step398210 : Forces 13 101 14 [3,1,10,0,5,0,7,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338582 : Forces 13 101 13 [3,1,10,0,5,0,7,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step398207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398208⟩, True.intro⟩, step398209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398211 : Forces 13 101 14 [3,1,10,0,5,0,7,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step398212 : Forces 13 101 14 [3,1,10,13,5,0,7,9,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step398213 : Forces 13 101 14 [3,1,10,0,5,13,7,9,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step443518 : Forces 13 101 16 [3,1,10,0,5,0,7,9,13,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step443519 : Forces 13 101 16 [3,1,10,15,5,0,7,9,13,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step443520 : Forces 13 101 16 [3,1,10,0,5,15,7,9,13,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step429913 : Forces 13 101 15 [3,1,10,0,5,0,7,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step443518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443519⟩, True.intro⟩, step443520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398214 : Forces 13 101 14 [3,1,10,0,5,0,7,9,13,12,6,2] [] Required := by
  refine advance 0 3 ?_ step429913
  decide +kernel

theorem step338583 : Forces 13 101 13 [3,1,10,0,5,0,7,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step398211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398212⟩, True.intro⟩, step398213⟩, True.intro⟩, True.intro⟩, step398214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242899 : Forces 13 101 12 [3,1,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step338579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step338580⟩, True.intro⟩, step338581⟩, True.intro⟩, True.intro⟩, step338582⟩, step338583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159009 : Forces 13 101 11 [3,1,10,0,5,0,7,9,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step242899
  decide +kernel

theorem step242900 : Forces 13 101 12 [3,1,0,10,5,0,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242901 : Forces 13 101 12 [3,1,11,10,5,0,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step242902 : Forces 13 101 12 [3,1,0,10,5,11,7,9,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step338584 : Forces 13 101 13 [3,1,0,10,5,0,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338585 : Forces 13 101 13 [3,1,12,10,5,0,7,9,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step338586 : Forces 13 101 13 [3,1,0,10,5,12,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338587 : Forces 13 101 13 [3,1,0,10,5,0,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242903 : Forces 13 101 12 [3,1,0,10,5,0,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step338584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338585⟩, True.intro⟩, True.intro⟩, step338586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338588 : Forces 13 101 13 [3,1,0,10,5,0,7,9,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338589 : Forces 13 101 13 [3,1,12,10,5,0,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step338590 : Forces 13 101 13 [3,1,0,10,5,12,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step398215 : Forces 13 101 14 [3,1,0,10,5,0,7,9,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step398216 : Forces 13 101 14 [3,1,13,10,5,0,7,9,12,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398217 : Forces 13 101 14 [3,1,0,10,5,13,7,9,12,11,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step338591 : Forces 13 101 13 [3,1,0,10,5,0,7,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step398215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398216⟩, True.intro⟩, True.intro⟩, step398217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242904 : Forces 13 101 12 [3,1,0,10,5,0,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step338588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338589⟩, True.intro⟩, True.intro⟩, step338590⟩, True.intro⟩, True.intro⟩, step338591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159010 : Forces 13 101 11 [3,1,0,10,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242901⟩, True.intro⟩, True.intro⟩, step242902⟩, True.intro⟩, True.intro⟩, step242903⟩, step242904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242905 : Forces 13 101 12 [3,1,0,0,5,10,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242906 : Forces 13 101 12 [3,1,11,0,5,10,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step242907 : Forces 13 101 12 [3,1,0,11,5,10,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step338592 : Forces 13 101 13 [3,1,0,0,5,10,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338593 : Forces 13 101 13 [3,1,12,0,5,10,7,9,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step338594 : Forces 13 101 13 [3,1,0,12,5,10,7,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338595 : Forces 13 101 13 [3,1,0,0,5,10,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242908 : Forces 13 101 12 [3,1,0,0,5,10,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step338592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338593⟩, step338594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242909 : Forces 13 101 12 [3,1,0,0,5,10,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step159011 : Forces 13 101 11 [3,1,0,0,5,10,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242906⟩, step242907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242908⟩, step242909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242910 : Forces 13 101 12 [3,1,0,0,5,0,7,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step398218 : Forces 13 101 14 [3,1,11,0,5,0,7,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429914 : Forces 13 101 15 [3,1,11,13,5,0,7,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step429915 : Forces 13 101 15 [3,1,11,13,5,14,7,9,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step429916 : Forces 13 101 15 [3,1,11,13,5,0,7,9,10,14,6,2] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step398219 : Forces 13 101 14 [3,1,11,13,5,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step429914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429917 : Forces 13 101 15 [3,1,11,0,5,13,7,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429918 : Forces 13 101 15 [3,1,11,14,5,13,7,9,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step429919 : Forces 13 101 15 [3,1,11,0,5,13,7,9,10,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step398220 : Forces 13 101 14 [3,1,11,0,5,13,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step429917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398221 : Forces 13 101 14 [3,1,11,0,5,0,7,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step338596 : Forces 13 101 13 [3,1,11,0,5,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step398218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398219⟩, True.intro⟩, step398220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242911 : Forces 13 101 12 [3,1,11,0,5,0,7,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step338596
  decide +kernel

theorem step242912 : Forces 13 101 12 [3,1,0,11,5,0,7,9,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step242913 : Forces 13 101 12 [3,1,0,0,5,11,7,9,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step242914 : Forces 13 101 12 [3,1,0,0,5,0,7,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159012 : Forces 13 101 11 [3,1,0,0,5,0,7,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step242910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242911⟩, step242912⟩, True.intro⟩, step242913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159013 : Forces 13 101 11 [3,1,0,0,5,0,7,9,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step94707 : Forces 13 101 10 [3,1,0,0,5,0,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step159008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159009⟩, step159010⟩, True.intro⟩, step159011⟩, True.intro⟩, True.intro⟩, step159012⟩, step159013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159014 : Forces 13 101 11 [3,1,0,0,5,0,7,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step338597 : Forces 13 101 13 [3,1,10,0,5,0,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step338598 : Forces 13 101 13 [3,1,10,12,5,0,7,0,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step398222 : Forces 13 101 14 [3,1,10,0,5,12,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step398223 : Forces 13 101 14 [3,1,10,13,5,12,7,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step443521 : Forces 13 101 16 [3,1,10,0,5,12,7,13,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443522 : Forces 13 101 16 [3,1,10,15,5,12,7,13,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step443523 : Forces 13 101 16 [3,1,10,0,5,12,7,13,9,15,6,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step429920 : Forces 13 101 15 [3,1,10,0,5,12,7,13,9,0,6,2] [] Required := by
  refine splitGap ?_ step443521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398224 : Forces 13 101 14 [3,1,10,0,5,12,7,13,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step429920
  decide +kernel

theorem step398225 : Forces 13 101 14 [3,1,10,0,5,12,7,0,9,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step338599 : Forces 13 101 13 [3,1,10,0,5,12,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step398222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398224⟩, True.intro⟩, step398225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398226 : Forces 13 101 14 [3,1,10,0,5,0,7,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step398227 : Forces 13 101 14 [3,1,10,13,5,0,7,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step443524 : Forces 13 101 16 [3,1,10,0,5,13,7,12,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443525 : Forces 13 101 16 [3,1,10,15,5,13,7,12,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step443526 : Forces 13 101 16 [3,1,10,0,5,13,7,12,9,15,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step429921 : Forces 13 101 15 [3,1,10,0,5,13,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step443524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398228 : Forces 13 101 14 [3,1,10,0,5,13,7,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step429921
  decide +kernel

theorem step398229 : Forces 13 101 14 [3,1,10,0,5,0,7,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338600 : Forces 13 101 13 [3,1,10,0,5,0,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step398226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398227⟩, True.intro⟩, step398228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398230 : Forces 13 101 14 [3,1,10,0,5,0,7,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step398231 : Forces 13 101 14 [3,1,10,13,5,0,7,0,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step398232 : Forces 13 101 14 [3,1,10,0,5,13,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step398233 : Forces 13 101 14 [3,1,10,0,5,0,7,13,9,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step338601 : Forces 13 101 13 [3,1,10,0,5,0,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step398230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398231⟩, True.intro⟩, step398232⟩, True.intro⟩, step398233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242915 : Forces 13 101 12 [3,1,10,0,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step338597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step338598⟩, True.intro⟩, step338599⟩, True.intro⟩, step338600⟩, True.intro⟩, step338601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159015 : Forces 13 101 11 [3,1,10,0,5,0,7,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step242915
  decide +kernel

theorem step242916 : Forces 13 101 12 [3,1,0,10,5,0,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242917 : Forces 13 101 12 [3,1,11,10,5,0,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step338602 : Forces 13 101 13 [3,1,0,10,5,11,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338603 : Forces 13 101 13 [3,1,12,10,5,11,7,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step398234 : Forces 13 101 14 [3,1,0,10,5,11,7,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398235 : Forces 13 101 14 [3,1,13,10,5,11,7,12,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step398236 : Forces 13 101 14 [3,1,0,10,5,11,7,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338604 : Forces 13 101 13 [3,1,0,10,5,11,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step398234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338605 : Forces 13 101 13 [3,1,0,10,5,11,7,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242918 : Forces 13 101 12 [3,1,0,10,5,11,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step338602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338604⟩, True.intro⟩, step338605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338606 : Forces 13 101 13 [3,1,0,10,5,0,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338607 : Forces 13 101 13 [3,1,12,10,5,0,7,11,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step338608 : Forces 13 101 13 [3,1,0,10,5,12,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338609 : Forces 13 101 13 [3,1,0,10,5,0,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242919 : Forces 13 101 12 [3,1,0,10,5,0,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step338606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338607⟩, True.intro⟩, True.intro⟩, step338608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338610 : Forces 13 101 13 [3,1,0,10,5,0,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338611 : Forces 13 101 13 [3,1,12,10,5,0,7,0,9,11,6,2] [] Required := by
  refine collision 1 5 8 12 28 ?_
  decide +kernel

theorem step338612 : Forces 13 101 13 [3,1,0,10,5,12,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step338613 : Forces 13 101 13 [3,1,0,10,5,0,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step242920 : Forces 13 101 12 [3,1,0,10,5,0,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step338610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338611⟩, True.intro⟩, True.intro⟩, step338612⟩, True.intro⟩, step338613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159016 : Forces 13 101 11 [3,1,0,10,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step242916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242917⟩, True.intro⟩, True.intro⟩, step242918⟩, True.intro⟩, step242919⟩, True.intro⟩, step242920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242921 : Forces 13 101 12 [3,1,0,0,5,10,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242922 : Forces 13 101 12 [3,1,11,0,5,10,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step338614 : Forces 13 101 13 [3,1,0,11,5,10,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338615 : Forces 13 101 13 [3,1,12,11,5,10,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step398237 : Forces 13 101 14 [3,1,0,11,5,10,7,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step398238 : Forces 13 101 14 [3,1,13,11,5,10,7,12,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step398239 : Forces 13 101 14 [3,1,0,11,5,10,7,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338616 : Forces 13 101 13 [3,1,0,11,5,10,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step398237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398240 : Forces 13 101 14 [3,1,0,11,5,10,7,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step398241 : Forces 13 101 14 [3,1,13,11,5,10,7,0,9,12,6,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step398242 : Forces 13 101 14 [3,1,0,11,5,10,7,13,9,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step338617 : Forces 13 101 13 [3,1,0,11,5,10,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step398240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242923 : Forces 13 101 12 [3,1,0,11,5,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step338614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338616⟩, True.intro⟩, step338617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338618 : Forces 13 101 13 [3,1,0,0,5,10,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429922 : Forces 13 101 15 [3,1,12,0,5,10,7,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429923 : Forces 13 101 15 [3,1,12,14,5,10,7,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step429924 : Forces 13 101 15 [3,1,12,0,5,10,7,11,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step398243 : Forces 13 101 14 [3,1,12,0,5,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step429922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338619 : Forces 13 101 13 [3,1,12,0,5,10,7,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step398243
  decide +kernel

theorem step338620 : Forces 13 101 13 [3,1,0,12,5,10,7,11,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step338621 : Forces 13 101 13 [3,1,0,0,5,10,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242924 : Forces 13 101 12 [3,1,0,0,5,10,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step338618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338619⟩, step338620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242925 : Forces 13 101 12 [3,1,0,0,5,10,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step159017 : Forces 13 101 11 [3,1,0,0,5,10,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step242921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242922⟩, step242923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242924⟩, True.intro⟩, step242925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242926 : Forces 13 101 12 [3,1,0,0,5,0,7,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step398244 : Forces 13 101 14 [3,1,11,0,5,0,7,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429925 : Forces 13 101 15 [3,1,11,13,5,0,7,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step429926 : Forces 13 101 15 [3,1,11,13,5,14,7,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step429927 : Forces 13 101 15 [3,1,11,13,5,0,7,10,9,14,6,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step398245 : Forces 13 101 14 [3,1,11,13,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step429925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429928 : Forces 13 101 15 [3,1,11,0,5,13,7,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429929 : Forces 13 101 15 [3,1,11,14,5,13,7,10,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step429930 : Forces 13 101 15 [3,1,11,0,5,13,7,10,9,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step398246 : Forces 13 101 14 [3,1,11,0,5,13,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step429928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398247 : Forces 13 101 14 [3,1,11,0,5,0,7,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step338622 : Forces 13 101 13 [3,1,11,0,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step398244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398245⟩, True.intro⟩, step398246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242927 : Forces 13 101 12 [3,1,11,0,5,0,7,10,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step338622
  decide +kernel

theorem step338623 : Forces 13 101 13 [3,1,0,11,5,0,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step338624 : Forces 13 101 13 [3,1,12,11,5,0,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step338625 : Forces 13 101 13 [3,1,0,11,5,12,7,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step398248 : Forces 13 101 14 [3,1,0,11,5,0,7,10,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step398249 : Forces 13 101 14 [3,1,13,11,5,0,7,10,9,12,6,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step398250 : Forces 13 101 14 [3,1,0,11,5,13,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step338626 : Forces 13 101 13 [3,1,0,11,5,0,7,10,9,12,6,2] [] Required := by
  refine splitGap ?_ step398248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398249⟩, True.intro⟩, True.intro⟩, step398250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242928 : Forces 13 101 12 [3,1,0,11,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step338623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338624⟩, True.intro⟩, True.intro⟩, step338625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338627 : Forces 13 101 13 [3,1,0,0,5,11,7,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338628 : Forces 13 101 13 [3,1,12,0,5,11,7,10,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338629 : Forces 13 101 13 [3,1,0,12,5,11,7,10,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step338630 : Forces 13 101 13 [3,1,0,0,5,11,7,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242929 : Forces 13 101 12 [3,1,0,0,5,11,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step338627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338628⟩, step338629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242930 : Forces 13 101 12 [3,1,0,0,5,0,7,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159018 : Forces 13 101 11 [3,1,0,0,5,0,7,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step242926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242927⟩, step242928⟩, True.intro⟩, step242929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242931 : Forces 13 101 12 [3,1,0,0,5,0,7,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step398251 : Forces 13 101 14 [3,1,11,0,5,0,7,0,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step398252 : Forces 13 101 14 [3,1,11,13,5,0,7,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step398253 : Forces 13 101 14 [3,1,11,0,5,13,7,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step429931 : Forces 13 101 15 [3,1,11,0,5,0,7,13,9,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step429932 : Forces 13 101 15 [3,1,11,14,5,0,7,13,9,10,6,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step429933 : Forces 13 101 15 [3,1,11,0,5,14,7,13,9,10,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step398254 : Forces 13 101 14 [3,1,11,0,5,0,7,13,9,10,6,2] [] Required := by
  refine splitGap ?_ step429931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429932⟩, True.intro⟩, step429933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338631 : Forces 13 101 13 [3,1,11,0,5,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step398251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398252⟩, True.intro⟩, step398253⟩, True.intro⟩, step398254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242932 : Forces 13 101 12 [3,1,11,0,5,0,7,0,9,10,6,2] [] Required := by
  refine advance 1 3 ?_ step338631
  decide +kernel

theorem step242933 : Forces 13 101 12 [3,1,0,11,5,0,7,0,9,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step242934 : Forces 13 101 12 [3,1,0,0,5,11,7,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step242935 : Forces 13 101 12 [3,1,0,0,5,0,7,11,9,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step159019 : Forces 13 101 11 [3,1,0,0,5,0,7,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step242931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242932⟩, step242933⟩, True.intro⟩, step242934⟩, True.intro⟩, step242935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94708 : Forces 13 101 10 [3,1,0,0,5,0,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step159014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159015⟩, step159016⟩, True.intro⟩, step159017⟩, True.intro⟩, step159018⟩, True.intro⟩, step159019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159020 : Forces 13 101 11 [3,1,0,0,5,0,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step159021 : Forces 13 101 11 [3,1,10,0,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step159022 : Forces 13 101 11 [3,1,0,10,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step159023 : Forces 13 101 11 [3,1,0,0,5,10,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step159024 : Forces 13 101 11 [3,1,0,0,5,0,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step242936 : Forces 13 101 12 [3,1,0,0,5,0,7,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step242937 : Forces 13 101 12 [3,1,11,0,5,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step338632 : Forces 13 101 13 [3,1,0,11,5,0,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338633 : Forces 13 101 13 [3,1,12,11,5,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step338634 : Forces 13 101 13 [3,1,0,11,5,12,7,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step338635 : Forces 13 101 13 [3,1,0,11,5,0,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242938 : Forces 13 101 12 [3,1,0,11,5,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step338632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338633⟩, True.intro⟩, True.intro⟩, step338634⟩, True.intro⟩, step338635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338636 : Forces 13 101 13 [3,1,0,0,5,11,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step338637 : Forces 13 101 13 [3,1,12,0,5,11,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338638 : Forces 13 101 13 [3,1,0,12,5,11,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step338639 : Forces 13 101 13 [3,1,0,0,5,11,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step242939 : Forces 13 101 12 [3,1,0,0,5,11,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step338636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338637⟩, step338638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338640 : Forces 13 101 13 [3,1,0,0,5,0,7,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step338641 : Forces 13 101 13 [3,1,12,0,5,0,7,11,10,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x3c63142908),(1,p 0x63182908)] ?_
  decide +kernel

theorem step338642 : Forces 13 101 13 [3,1,0,12,5,0,7,11,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step338643 : Forces 13 101 13 [3,1,0,0,5,12,7,11,10,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step242940 : Forces 13 101 12 [3,1,0,0,5,0,7,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step338640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338641⟩, step338642⟩, True.intro⟩, step338643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159025 : Forces 13 101 11 [3,1,0,0,5,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step242936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242937⟩, step242938⟩, True.intro⟩, step242939⟩, True.intro⟩, step242940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94709 : Forces 13 101 10 [3,1,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step159020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159021⟩, step159022⟩, True.intro⟩, step159023⟩, True.intro⟩, step159024⟩, step159025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46174 : Forces 13 101 9 [3,1,0,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step94703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94704⟩, step94705⟩, True.intro⟩, step94706⟩, True.intro⟩, step94707⟩, step94708⟩, step94709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20287 : Forces 13 101 8 [3,1,0,0,5,0,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46174
  decide +kernel

end Pure13L101

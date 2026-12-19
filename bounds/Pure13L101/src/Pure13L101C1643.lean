import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step151143 : Forces 13 101 11 [1,6,0,8,0,0,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step230865 : Forces 13 101 12 [1,6,10,8,0,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step325178 : Forces 13 101 13 [1,6,10,8,11,0,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step325179 : Forces 13 101 13 [1,6,10,8,11,12,4,9,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step325180 : Forces 13 101 13 [1,6,10,8,11,0,4,9,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step325181 : Forces 13 101 13 [1,6,10,8,11,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230866 : Forces 13 101 12 [1,6,10,8,11,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325179⟩, True.intro⟩, True.intro⟩, step325180⟩, step325181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230867 : Forces 13 101 12 [1,6,10,8,0,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step230868 : Forces 13 101 12 [1,6,10,8,0,0,4,9,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step230869 : Forces 13 101 12 [1,6,10,8,0,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151144 : Forces 13 101 11 [1,6,10,8,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230866⟩, step230867⟩, True.intro⟩, True.intro⟩, step230868⟩, step230869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230870 : Forces 13 101 12 [1,6,0,8,10,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step230871 : Forces 13 101 12 [1,6,11,8,10,0,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step325182 : Forces 13 101 13 [1,6,0,8,10,11,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325183 : Forces 13 101 13 [1,6,12,8,10,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325184 : Forces 13 101 13 [1,6,0,8,10,11,4,9,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325185 : Forces 13 101 13 [1,6,0,8,10,11,4,9,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230872 : Forces 13 101 12 [1,6,0,8,10,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325184⟩, step325185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325186 : Forces 13 101 13 [1,6,0,8,10,0,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325187 : Forces 13 101 13 [1,6,12,8,10,0,4,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step426899 : Forces 13 101 15 [1,6,0,8,10,12,4,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426900 : Forces 13 101 15 [1,6,14,8,10,12,4,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426901 : Forces 13 101 15 [1,6,0,8,10,12,4,9,11,14,3,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step391731 : Forces 13 101 14 [1,6,0,8,10,12,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step426899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325188 : Forces 13 101 13 [1,6,0,8,10,12,4,9,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391731
  decide +kernel

theorem step325189 : Forces 13 101 13 [1,6,0,8,10,0,4,9,11,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step230873 : Forces 13 101 12 [1,6,0,8,10,0,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step325186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325187⟩, True.intro⟩, True.intro⟩, step325188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325190 : Forces 13 101 13 [1,6,0,8,10,0,4,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step325191 : Forces 13 101 13 [1,6,12,8,10,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325192 : Forces 13 101 13 [1,6,0,8,10,12,4,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step325193 : Forces 13 101 13 [1,6,0,8,10,0,4,9,12,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step230874 : Forces 13 101 12 [1,6,0,8,10,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step325190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325191⟩, True.intro⟩, True.intro⟩, step325192⟩, True.intro⟩, True.intro⟩, step325193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151145 : Forces 13 101 11 [1,6,0,8,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230871⟩, True.intro⟩, True.intro⟩, step230872⟩, True.intro⟩, True.intro⟩, step230873⟩, step230874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230875 : Forces 13 101 12 [1,6,0,8,0,10,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step325194 : Forces 13 101 13 [1,6,11,8,0,10,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step325195 : Forces 13 101 13 [1,6,11,8,12,10,4,9,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step325196 : Forces 13 101 13 [1,6,11,8,0,10,4,9,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step325197 : Forces 13 101 13 [1,6,11,8,0,10,4,9,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230876 : Forces 13 101 12 [1,6,11,8,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325196⟩, step325197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325198 : Forces 13 101 13 [1,6,0,8,11,10,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325199 : Forces 13 101 13 [1,6,12,8,11,10,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step325200 : Forces 13 101 13 [1,6,0,8,11,10,4,9,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step448681 : Forces 13 101 17 [1,6,0,8,11,10,4,9,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448682 : Forces 13 101 17 [1,6,16,8,11,10,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step448683 : Forces 13 101 17 [1,6,0,8,11,10,4,9,16,12,3,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step442454 : Forces 13 101 16 [1,6,0,8,11,10,4,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step448681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426902 : Forces 13 101 15 [1,6,0,8,11,10,4,9,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442454
  decide +kernel

theorem step391732 : Forces 13 101 14 [1,6,0,8,11,10,4,9,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step426902
  decide +kernel

theorem step325201 : Forces 13 101 13 [1,6,0,8,11,10,4,9,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step391732
  decide +kernel

theorem step230877 : Forces 13 101 12 [1,6,0,8,11,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325200⟩, step325201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325202 : Forces 13 101 13 [1,6,0,8,0,10,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325203 : Forces 13 101 13 [1,6,12,8,0,10,4,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step325204 : Forces 13 101 13 [1,6,0,8,12,10,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325205 : Forces 13 101 13 [1,6,0,8,0,10,4,9,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step230878 : Forces 13 101 12 [1,6,0,8,0,10,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step325202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325203⟩, True.intro⟩, step325204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230879 : Forces 13 101 12 [1,6,0,8,0,10,4,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151146 : Forces 13 101 11 [1,6,0,8,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230876⟩, True.intro⟩, step230877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230878⟩, step230879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230880 : Forces 13 101 12 [1,6,0,8,0,0,4,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step230881 : Forces 13 101 12 [1,6,11,8,0,0,4,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step230882 : Forces 13 101 12 [1,6,0,8,11,0,4,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step325206 : Forces 13 101 13 [1,6,0,8,0,11,4,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325207 : Forces 13 101 13 [1,6,12,8,0,11,4,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step325208 : Forces 13 101 13 [1,6,0,8,12,11,4,9,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step325209 : Forces 13 101 13 [1,6,0,8,0,11,4,9,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230883 : Forces 13 101 12 [1,6,0,8,0,11,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step325206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325207⟩, True.intro⟩, step325208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230884 : Forces 13 101 12 [1,6,0,8,0,0,4,9,10,11,3,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step151147 : Forces 13 101 11 [1,6,0,8,0,0,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step230880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230881⟩, True.intro⟩, step230882⟩, step230883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151148 : Forces 13 101 11 [1,6,0,8,0,0,4,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88727 : Forces 13 101 10 [1,6,0,8,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151144⟩, True.intro⟩, step151145⟩, step151146⟩, True.intro⟩, True.intro⟩, step151147⟩, step151148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151149 : Forces 13 101 11 [1,6,0,8,0,0,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step230885 : Forces 13 101 12 [1,6,10,8,0,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step325210 : Forces 13 101 13 [1,6,10,8,11,0,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325211 : Forces 13 101 13 [1,6,10,8,11,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step325212 : Forces 13 101 13 [1,6,10,8,11,0,4,12,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step325213 : Forces 13 101 13 [1,6,10,8,11,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230886 : Forces 13 101 12 [1,6,10,8,11,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325211⟩, True.intro⟩, step325212⟩, True.intro⟩, step325213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325214 : Forces 13 101 13 [1,6,10,8,0,11,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391733 : Forces 13 101 14 [1,6,10,8,12,11,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step391734 : Forces 13 101 14 [1,6,10,8,12,11,4,13,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step391735 : Forces 13 101 14 [1,6,10,8,12,11,4,0,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325215 : Forces 13 101 13 [1,6,10,8,12,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391734⟩, True.intro⟩, step391735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325216 : Forces 13 101 13 [1,6,10,8,0,11,4,12,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step325217 : Forces 13 101 13 [1,6,10,8,0,11,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230887 : Forces 13 101 12 [1,6,10,8,0,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325215⟩, True.intro⟩, True.intro⟩, step325216⟩, True.intro⟩, step325217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230888 : Forces 13 101 12 [1,6,10,8,0,0,4,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step230889 : Forces 13 101 12 [1,6,10,8,0,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151150 : Forces 13 101 11 [1,6,10,8,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230886⟩, step230887⟩, True.intro⟩, step230888⟩, True.intro⟩, step230889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230890 : Forces 13 101 12 [1,6,0,8,10,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step230891 : Forces 13 101 12 [1,6,11,8,10,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step325218 : Forces 13 101 13 [1,6,0,8,10,11,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325219 : Forces 13 101 13 [1,6,12,8,10,11,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325220 : Forces 13 101 13 [1,6,0,8,10,11,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325221 : Forces 13 101 13 [1,6,0,8,10,11,4,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230892 : Forces 13 101 12 [1,6,0,8,10,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325220⟩, True.intro⟩, step325221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325222 : Forces 13 101 13 [1,6,0,8,10,0,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325223 : Forces 13 101 13 [1,6,12,8,10,0,4,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step391736 : Forces 13 101 14 [1,6,0,8,10,12,4,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391737 : Forces 13 101 14 [1,6,13,8,10,12,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step391738 : Forces 13 101 14 [1,6,0,8,10,12,4,11,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325224 : Forces 13 101 13 [1,6,0,8,10,12,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step391736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325225 : Forces 13 101 13 [1,6,0,8,10,0,4,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step230893 : Forces 13 101 12 [1,6,0,8,10,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step325222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325223⟩, True.intro⟩, True.intro⟩, step325224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325226 : Forces 13 101 13 [1,6,0,8,10,0,4,0,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325227 : Forces 13 101 13 [1,6,12,8,10,0,4,0,9,11,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step325228 : Forces 13 101 13 [1,6,0,8,10,12,4,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step325229 : Forces 13 101 13 [1,6,0,8,10,0,4,12,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step230894 : Forces 13 101 12 [1,6,0,8,10,0,4,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step325226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325227⟩, True.intro⟩, True.intro⟩, step325228⟩, True.intro⟩, step325229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151151 : Forces 13 101 11 [1,6,0,8,10,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230891⟩, True.intro⟩, True.intro⟩, step230892⟩, True.intro⟩, step230893⟩, True.intro⟩, step230894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230895 : Forces 13 101 12 [1,6,0,8,0,10,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step325230 : Forces 13 101 13 [1,6,11,8,0,10,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325231 : Forces 13 101 13 [1,6,11,8,12,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step325232 : Forces 13 101 13 [1,6,11,8,0,10,4,12,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step325233 : Forces 13 101 13 [1,6,11,8,0,10,4,0,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230896 : Forces 13 101 12 [1,6,11,8,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325231⟩, True.intro⟩, True.intro⟩, step325232⟩, True.intro⟩, step325233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325234 : Forces 13 101 13 [1,6,0,8,11,10,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325235 : Forces 13 101 13 [1,6,12,8,11,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step325236 : Forces 13 101 13 [1,6,0,8,11,10,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step325237 : Forces 13 101 13 [1,6,0,8,11,10,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step230897 : Forces 13 101 12 [1,6,0,8,11,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325236⟩, True.intro⟩, step325237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325238 : Forces 13 101 13 [1,6,0,8,0,10,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325239 : Forces 13 101 13 [1,6,12,8,0,10,4,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step325240 : Forces 13 101 13 [1,6,0,8,12,10,4,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325241 : Forces 13 101 13 [1,6,0,8,0,10,4,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step230898 : Forces 13 101 12 [1,6,0,8,0,10,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step325238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325239⟩, True.intro⟩, step325240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230899 : Forces 13 101 12 [1,6,0,8,0,10,4,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151152 : Forces 13 101 11 [1,6,0,8,0,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230896⟩, True.intro⟩, step230897⟩, True.intro⟩, True.intro⟩, step230898⟩, True.intro⟩, step230899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230900 : Forces 13 101 12 [1,6,0,8,0,0,4,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step230901 : Forces 13 101 12 [1,6,11,8,0,0,4,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step230902 : Forces 13 101 12 [1,6,0,8,11,0,4,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step325242 : Forces 13 101 13 [1,6,0,8,0,11,4,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step325243 : Forces 13 101 13 [1,6,12,8,0,11,4,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step325244 : Forces 13 101 13 [1,6,0,8,12,11,4,10,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step325245 : Forces 13 101 13 [1,6,0,8,0,11,4,10,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230903 : Forces 13 101 12 [1,6,0,8,0,11,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step325242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325243⟩, True.intro⟩, step325244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230904 : Forces 13 101 12 [1,6,0,8,0,0,4,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151153 : Forces 13 101 11 [1,6,0,8,0,0,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step230900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230901⟩, True.intro⟩, step230902⟩, step230903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230905 : Forces 13 101 12 [1,6,0,8,0,0,4,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step230906 : Forces 13 101 12 [1,6,11,8,0,0,4,0,9,10,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step230907 : Forces 13 101 12 [1,6,0,8,11,0,4,0,9,10,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step230908 : Forces 13 101 12 [1,6,0,8,0,11,4,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step230909 : Forces 13 101 12 [1,6,0,8,0,0,4,11,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step151154 : Forces 13 101 11 [1,6,0,8,0,0,4,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step230905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230906⟩, True.intro⟩, step230907⟩, step230908⟩, True.intro⟩, step230909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88728 : Forces 13 101 10 [1,6,0,8,0,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151150⟩, True.intro⟩, step151151⟩, step151152⟩, True.intro⟩, step151153⟩, True.intro⟩, step151154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151155 : Forces 13 101 11 [1,6,0,8,0,0,4,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step151156 : Forces 13 101 11 [1,6,10,8,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x55121071e294a)] ?_
  decide +kernel

theorem step230910 : Forces 13 101 12 [1,6,0,8,10,0,4,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step230911 : Forces 13 101 12 [1,6,11,8,10,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step391739 : Forces 13 101 14 [1,6,0,8,10,11,4,0,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step391740 : Forces 13 101 14 [1,6,13,8,10,11,4,0,0,9,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step391741 : Forces 13 101 14 [1,6,0,8,10,11,4,13,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step391742 : Forces 13 101 14 [1,6,0,8,10,11,4,0,13,9,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step325246 : Forces 13 101 13 [1,6,0,8,10,11,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step391739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391741⟩, step391742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230912 : Forces 13 101 12 [1,6,0,8,10,11,4,0,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325246
  decide +kernel

theorem step391743 : Forces 13 101 14 [1,6,0,8,10,0,4,11,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step391744 : Forces 13 101 14 [1,6,13,8,10,0,4,11,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x94a4398c),(1,p 0x4a52)] ?_
  decide +kernel

theorem step391745 : Forces 13 101 14 [1,6,0,8,10,13,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step448684 : Forces 13 101 17 [1,6,0,8,10,0,4,11,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448685 : Forces 13 101 17 [1,6,16,8,10,0,4,11,13,9,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step448686 : Forces 13 101 17 [1,6,0,8,10,16,4,11,13,9,3,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step442455 : Forces 13 101 16 [1,6,0,8,10,0,4,11,13,9,3,2] [] Required := by
  refine splitGap ?_ step448684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448685⟩, True.intro⟩, True.intro⟩, step448686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426903 : Forces 13 101 15 [1,6,0,8,10,0,4,11,13,9,3,2] [] Required := by
  refine advance 6 8 ?_ step442455
  decide +kernel

theorem step391746 : Forces 13 101 14 [1,6,0,8,10,0,4,11,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426903
  decide +kernel

theorem step325247 : Forces 13 101 13 [1,6,0,8,10,0,4,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step391743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391744⟩, True.intro⟩, True.intro⟩, step391745⟩, True.intro⟩, True.intro⟩, step391746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230913 : Forces 13 101 12 [1,6,0,8,10,0,4,11,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325247
  decide +kernel

theorem step391747 : Forces 13 101 14 [1,6,0,8,10,0,4,0,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step391748 : Forces 13 101 14 [1,6,13,8,10,0,4,0,11,9,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step391749 : Forces 13 101 14 [1,6,0,8,10,13,4,0,11,9,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step442456 : Forces 13 101 16 [1,6,0,8,10,0,4,13,11,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442457 : Forces 13 101 16 [1,6,15,8,10,0,4,13,11,9,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step442458 : Forces 13 101 16 [1,6,0,8,10,15,4,13,11,9,3,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step426904 : Forces 13 101 15 [1,6,0,8,10,0,4,13,11,9,3,2] [] Required := by
  refine splitGap ?_ step442456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442457⟩, True.intro⟩, True.intro⟩, step442458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391750 : Forces 13 101 14 [1,6,0,8,10,0,4,13,11,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426904
  decide +kernel

theorem step325248 : Forces 13 101 13 [1,6,0,8,10,0,4,0,11,9,3,2] [] Required := by
  refine splitGap ?_ step391747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391748⟩, True.intro⟩, True.intro⟩, step391749⟩, True.intro⟩, step391750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230914 : Forces 13 101 12 [1,6,0,8,10,0,4,0,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325248
  decide +kernel

theorem step151157 : Forces 13 101 11 [1,6,0,8,10,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step230910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230911⟩, True.intro⟩, True.intro⟩, step230912⟩, True.intro⟩, step230913⟩, step230914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151158 : Forces 13 101 11 [1,6,0,8,0,10,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step151159 : Forces 13 101 11 [1,6,0,8,0,0,4,10,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step230915 : Forces 13 101 12 [1,6,0,8,0,0,4,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step230916 : Forces 13 101 12 [1,6,11,8,0,0,4,0,10,9,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step230917 : Forces 13 101 12 [1,6,0,8,11,0,4,0,10,9,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step391751 : Forces 13 101 14 [1,6,0,8,0,11,4,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step391752 : Forces 13 101 14 [1,6,13,8,0,11,4,0,10,9,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step391753 : Forces 13 101 14 [1,6,0,8,13,11,4,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step391754 : Forces 13 101 14 [1,6,0,8,0,11,4,13,10,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529418c6)] ?_
  decide +kernel

theorem step325249 : Forces 13 101 13 [1,6,0,8,0,11,4,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step391751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391752⟩, True.intro⟩, step391753⟩, True.intro⟩, True.intro⟩, step391754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230918 : Forces 13 101 12 [1,6,0,8,0,11,4,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325249
  decide +kernel

theorem step230919 : Forces 13 101 12 [1,6,0,8,0,0,4,11,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step151160 : Forces 13 101 11 [1,6,0,8,0,0,4,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step230915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230916⟩, True.intro⟩, step230917⟩, step230918⟩, True.intro⟩, step230919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88729 : Forces 13 101 10 [1,6,0,8,0,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step151155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151156⟩, True.intro⟩, step151157⟩, step151158⟩, True.intro⟩, step151159⟩, step151160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88730 : Forces 13 101 10 [1,6,0,0,8,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step151161 : Forces 13 101 11 [1,6,9,0,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step230920 : Forces 13 101 12 [1,6,9,10,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step230921 : Forces 13 101 12 [1,6,9,10,8,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step230922 : Forces 13 101 12 [1,6,9,10,8,0,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step325250 : Forces 13 101 13 [1,6,9,10,8,0,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325251 : Forces 13 101 13 [1,6,9,10,8,12,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325252 : Forces 13 101 13 [1,6,9,10,8,0,4,12,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step325253 : Forces 13 101 13 [1,6,9,10,8,0,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230923 : Forces 13 101 12 [1,6,9,10,8,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325251⟩, True.intro⟩, step325252⟩, True.intro⟩, step325253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230924 : Forces 13 101 12 [1,6,9,10,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151162 : Forces 13 101 11 [1,6,9,10,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230921⟩, True.intro⟩, step230922⟩, step230923⟩, step230924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230925 : Forces 13 101 12 [1,6,9,0,8,10,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step230926 : Forces 13 101 12 [1,6,9,11,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c),(1,p 0x6554c941c420c)] ?_
  decide +kernel

theorem step230927 : Forces 13 101 12 [1,6,9,0,8,10,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step325254 : Forces 13 101 13 [1,6,9,0,8,10,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391755 : Forces 13 101 14 [1,6,9,12,8,10,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step391756 : Forces 13 101 14 [1,6,9,12,8,10,4,13,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step391757 : Forces 13 101 14 [1,6,9,12,8,10,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step325255 : Forces 13 101 13 [1,6,9,12,8,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391756⟩, True.intro⟩, step391757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325256 : Forces 13 101 13 [1,6,9,0,8,10,4,12,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step325257 : Forces 13 101 13 [1,6,9,0,8,10,4,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230928 : Forces 13 101 12 [1,6,9,0,8,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325256⟩, True.intro⟩, step325257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230929 : Forces 13 101 12 [1,6,9,0,8,10,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151163 : Forces 13 101 11 [1,6,9,0,8,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230927⟩, step230928⟩, step230929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230930 : Forces 13 101 12 [1,6,9,0,8,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step325258 : Forces 13 101 13 [1,6,9,11,8,0,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step325259 : Forces 13 101 13 [1,6,9,11,8,12,4,10,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step325260 : Forces 13 101 13 [1,6,9,11,8,0,4,10,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step325261 : Forces 13 101 13 [1,6,9,11,8,0,4,10,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230931 : Forces 13 101 12 [1,6,9,11,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325259⟩, True.intro⟩, True.intro⟩, step325260⟩, step325261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230932 : Forces 13 101 12 [1,6,9,0,8,11,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step325262 : Forces 13 101 13 [1,6,9,0,8,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step325263 : Forces 13 101 13 [1,6,9,12,8,0,4,10,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step325264 : Forces 13 101 13 [1,6,9,0,8,12,4,10,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325265 : Forces 13 101 13 [1,6,9,0,8,0,4,10,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230933 : Forces 13 101 12 [1,6,9,0,8,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step325262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325263⟩, True.intro⟩, step325264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230934 : Forces 13 101 12 [1,6,9,0,8,0,4,10,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151164 : Forces 13 101 11 [1,6,9,0,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step230930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230931⟩, True.intro⟩, step230932⟩, True.intro⟩, True.intro⟩, step230933⟩, step230934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230935 : Forces 13 101 12 [1,6,9,0,8,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325266 : Forces 13 101 13 [1,6,9,11,8,0,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325267 : Forces 13 101 13 [1,6,9,11,8,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step325268 : Forces 13 101 13 [1,6,9,11,8,0,4,12,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step325269 : Forces 13 101 13 [1,6,9,11,8,0,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230936 : Forces 13 101 12 [1,6,9,11,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325267⟩, True.intro⟩, step325268⟩, True.intro⟩, step325269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230937 : Forces 13 101 12 [1,6,9,0,8,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step230938 : Forces 13 101 12 [1,6,9,0,8,0,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step230939 : Forces 13 101 12 [1,6,9,0,8,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151165 : Forces 13 101 11 [1,6,9,0,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step230935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230936⟩, True.intro⟩, step230937⟩, True.intro⟩, step230938⟩, True.intro⟩, step230939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151166 : Forces 13 101 11 [1,6,9,0,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88731 : Forces 13 101 10 [1,6,9,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151162⟩, True.intro⟩, step151163⟩, True.intro⟩, step151164⟩, step151165⟩, step151166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151167 : Forces 13 101 11 [1,6,0,9,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step151168 : Forces 13 101 11 [1,6,10,9,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step230940 : Forces 13 101 12 [1,6,0,9,8,10,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step230941 : Forces 13 101 12 [1,6,11,9,8,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step325270 : Forces 13 101 13 [1,6,0,9,8,10,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325271 : Forces 13 101 13 [1,6,12,9,8,10,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step325272 : Forces 13 101 13 [1,6,0,9,8,10,4,11,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step325273 : Forces 13 101 13 [1,6,0,9,8,10,4,11,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230942 : Forces 13 101 12 [1,6,0,9,8,10,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step325270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325272⟩, step325273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325274 : Forces 13 101 13 [1,6,0,9,8,10,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325275 : Forces 13 101 13 [1,6,12,9,8,10,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step325276 : Forces 13 101 13 [1,6,0,9,8,10,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step325277 : Forces 13 101 13 [1,6,0,9,8,10,4,0,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230943 : Forces 13 101 12 [1,6,0,9,8,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325276⟩, True.intro⟩, step325277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230944 : Forces 13 101 12 [1,6,0,9,8,10,4,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151169 : Forces 13 101 11 [1,6,0,9,8,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230942⟩, step230943⟩, step230944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230945 : Forces 13 101 12 [1,6,0,9,8,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step230946 : Forces 13 101 12 [1,6,11,9,8,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step325278 : Forces 13 101 13 [1,6,0,9,8,11,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325279 : Forces 13 101 13 [1,6,12,9,8,11,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step391758 : Forces 13 101 14 [1,6,0,9,8,11,4,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391759 : Forces 13 101 14 [1,6,13,9,8,11,4,10,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step391760 : Forces 13 101 14 [1,6,0,9,8,11,4,10,12,13,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step325280 : Forces 13 101 13 [1,6,0,9,8,11,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step391758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325281 : Forces 13 101 13 [1,6,0,9,8,11,4,10,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230947 : Forces 13 101 12 [1,6,0,9,8,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325280⟩, step325281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325282 : Forces 13 101 13 [1,6,0,9,8,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325283 : Forces 13 101 13 [1,6,12,9,8,0,4,10,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step391761 : Forces 13 101 14 [1,6,0,9,8,12,4,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391762 : Forces 13 101 14 [1,6,13,9,8,12,4,10,11,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step391763 : Forces 13 101 14 [1,6,0,9,8,12,4,10,11,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step325284 : Forces 13 101 13 [1,6,0,9,8,12,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step391761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325285 : Forces 13 101 13 [1,6,0,9,8,0,4,10,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230948 : Forces 13 101 12 [1,6,0,9,8,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step325282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325283⟩, True.intro⟩, True.intro⟩, step325284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230949 : Forces 13 101 12 [1,6,0,9,8,0,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151170 : Forces 13 101 11 [1,6,0,9,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step230945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230946⟩, True.intro⟩, True.intro⟩, step230947⟩, True.intro⟩, True.intro⟩, step230948⟩, step230949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230950 : Forces 13 101 12 [1,6,0,9,8,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step230951 : Forces 13 101 12 [1,6,11,9,8,0,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step325286 : Forces 13 101 13 [1,6,0,9,8,11,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325287 : Forces 13 101 13 [1,6,12,9,8,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step391764 : Forces 13 101 14 [1,6,0,9,8,11,4,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391765 : Forces 13 101 14 [1,6,13,9,8,11,4,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step391766 : Forces 13 101 14 [1,6,0,9,8,11,4,12,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step325288 : Forces 13 101 13 [1,6,0,9,8,11,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step391764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325289 : Forces 13 101 13 [1,6,0,9,8,11,4,0,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230952 : Forces 13 101 12 [1,6,0,9,8,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325288⟩, True.intro⟩, step325289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325290 : Forces 13 101 13 [1,6,0,9,8,0,4,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325291 : Forces 13 101 13 [1,6,12,9,8,0,4,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step391767 : Forces 13 101 14 [1,6,0,9,8,12,4,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391768 : Forces 13 101 14 [1,6,13,9,8,12,4,11,10,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step391769 : Forces 13 101 14 [1,6,0,9,8,12,4,11,10,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step325292 : Forces 13 101 13 [1,6,0,9,8,12,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step391767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325293 : Forces 13 101 13 [1,6,0,9,8,0,4,11,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step230953 : Forces 13 101 12 [1,6,0,9,8,0,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step325290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325291⟩, True.intro⟩, True.intro⟩, step325292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325294 : Forces 13 101 13 [1,6,0,9,8,0,4,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325295 : Forces 13 101 13 [1,6,12,9,8,0,4,0,10,11,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step325296 : Forces 13 101 13 [1,6,0,9,8,12,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step325297 : Forces 13 101 13 [1,6,0,9,8,0,4,12,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step230954 : Forces 13 101 12 [1,6,0,9,8,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step325294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325295⟩, True.intro⟩, True.intro⟩, step325296⟩, True.intro⟩, step325297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151171 : Forces 13 101 11 [1,6,0,9,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step230950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230951⟩, True.intro⟩, True.intro⟩, step230952⟩, True.intro⟩, step230953⟩, True.intro⟩, step230954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230955 : Forces 13 101 12 [1,6,0,9,8,0,4,0,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step230956 : Forces 13 101 12 [1,6,11,9,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step230957 : Forces 13 101 12 [1,6,0,9,8,11,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step230958 : Forces 13 101 12 [1,6,0,9,8,0,4,11,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step325298 : Forces 13 101 13 [1,6,0,9,8,0,4,0,11,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325299 : Forces 13 101 13 [1,6,12,9,8,0,4,0,11,10,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step325300 : Forces 13 101 13 [1,6,0,9,8,12,4,0,11,10,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step426905 : Forces 13 101 15 [1,6,0,9,8,0,4,12,11,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step426906 : Forces 13 101 15 [1,6,14,9,8,0,4,12,11,10,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step426907 : Forces 13 101 15 [1,6,0,9,8,14,4,12,11,10,3,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step391770 : Forces 13 101 14 [1,6,0,9,8,0,4,12,11,10,3,2] [] Required := by
  refine splitGap ?_ step426905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426906⟩, True.intro⟩, True.intro⟩, step426907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325301 : Forces 13 101 13 [1,6,0,9,8,0,4,12,11,10,3,2] [] Required := by
  refine advance 9 11 ?_ step391770
  decide +kernel

theorem step230959 : Forces 13 101 12 [1,6,0,9,8,0,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step325298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325299⟩, True.intro⟩, True.intro⟩, step325300⟩, True.intro⟩, step325301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151172 : Forces 13 101 11 [1,6,0,9,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step230955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230956⟩, True.intro⟩, True.intro⟩, step230957⟩, True.intro⟩, step230958⟩, step230959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88732 : Forces 13 101 10 [1,6,0,9,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151168⟩, True.intro⟩, True.intro⟩, step151169⟩, True.intro⟩, step151170⟩, step151171⟩, step151172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151173 : Forces 13 101 11 [1,6,0,0,8,9,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step151174 : Forces 13 101 11 [1,6,10,0,8,9,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step230960 : Forces 13 101 12 [1,6,0,10,8,9,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step230961 : Forces 13 101 12 [1,6,11,10,8,9,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step325302 : Forces 13 101 13 [1,6,0,10,8,9,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325303 : Forces 13 101 13 [1,6,12,10,8,9,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325304 : Forces 13 101 13 [1,6,0,10,8,9,4,11,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step325305 : Forces 13 101 13 [1,6,0,10,8,9,4,11,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step230962 : Forces 13 101 12 [1,6,0,10,8,9,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step325302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325304⟩, step325305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325306 : Forces 13 101 13 [1,6,0,10,8,9,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325307 : Forces 13 101 13 [1,6,12,10,8,9,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325308 : Forces 13 101 13 [1,6,0,10,8,9,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step325309 : Forces 13 101 13 [1,6,0,10,8,9,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step230963 : Forces 13 101 12 [1,6,0,10,8,9,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325308⟩, True.intro⟩, step325309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325310 : Forces 13 101 13 [1,6,0,10,8,9,4,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step325311 : Forces 13 101 13 [1,6,12,10,8,9,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325312 : Forces 13 101 13 [1,6,0,10,8,9,4,12,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step442459 : Forces 13 101 16 [1,6,0,10,8,9,4,0,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step442460 : Forces 13 101 16 [1,6,15,10,8,9,4,0,12,11,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step442461 : Forces 13 101 16 [1,6,0,10,8,9,4,15,12,11,3,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step426908 : Forces 13 101 15 [1,6,0,10,8,9,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step442459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391771 : Forces 13 101 14 [1,6,0,10,8,9,4,0,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426908
  decide +kernel

theorem step325313 : Forces 13 101 13 [1,6,0,10,8,9,4,0,12,11,3,2] [] Required := by
  refine advance 5 7 ?_ step391771
  decide +kernel

theorem step230964 : Forces 13 101 12 [1,6,0,10,8,9,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step325310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325312⟩, step325313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151175 : Forces 13 101 11 [1,6,0,10,8,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230962⟩, step230963⟩, step230964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230965 : Forces 13 101 12 [1,6,0,0,8,9,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step230966 : Forces 13 101 12 [1,6,11,0,8,9,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step325314 : Forces 13 101 13 [1,6,0,11,8,9,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325315 : Forces 13 101 13 [1,6,12,11,8,9,4,10,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step442462 : Forces 13 101 16 [1,6,0,11,8,9,4,10,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442463 : Forces 13 101 16 [1,6,15,11,8,9,4,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step442464 : Forces 13 101 16 [1,6,0,11,8,9,4,10,12,15,3,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step426909 : Forces 13 101 15 [1,6,0,11,8,9,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step442462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391772 : Forces 13 101 14 [1,6,0,11,8,9,4,10,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step426909
  decide +kernel

theorem step325316 : Forces 13 101 13 [1,6,0,11,8,9,4,10,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391772
  decide +kernel

theorem step325317 : Forces 13 101 13 [1,6,0,11,8,9,4,10,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step230967 : Forces 13 101 12 [1,6,0,11,8,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325316⟩, step325317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230968 : Forces 13 101 12 [1,6,0,0,8,9,4,10,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step230969 : Forces 13 101 12 [1,6,0,0,8,9,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151176 : Forces 13 101 11 [1,6,0,0,8,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step230965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230966⟩, step230967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230968⟩, step230969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230970 : Forces 13 101 12 [1,6,0,0,8,9,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step230971 : Forces 13 101 12 [1,6,11,0,8,9,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step325318 : Forces 13 101 13 [1,6,0,11,8,9,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325319 : Forces 13 101 13 [1,6,12,11,8,9,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step426910 : Forces 13 101 15 [1,6,0,11,8,9,4,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426911 : Forces 13 101 15 [1,6,14,11,8,9,4,12,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step426912 : Forces 13 101 15 [1,6,0,11,8,9,4,12,10,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step391773 : Forces 13 101 14 [1,6,0,11,8,9,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step426910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325320 : Forces 13 101 13 [1,6,0,11,8,9,4,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step391773
  decide +kernel

theorem step325321 : Forces 13 101 13 [1,6,0,11,8,9,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step230972 : Forces 13 101 12 [1,6,0,11,8,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325320⟩, True.intro⟩, step325321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230973 : Forces 13 101 12 [1,6,0,0,8,9,4,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step230974 : Forces 13 101 12 [1,6,0,0,8,9,4,0,10,11,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step151177 : Forces 13 101 11 [1,6,0,0,8,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step230970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230971⟩, step230972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230973⟩, True.intro⟩, step230974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151178 : Forces 13 101 11 [1,6,0,0,8,9,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88733 : Forces 13 101 10 [1,6,0,0,8,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151174⟩, step151175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151176⟩, step151177⟩, step151178⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

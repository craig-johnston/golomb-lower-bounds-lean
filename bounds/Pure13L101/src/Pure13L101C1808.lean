import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45060 : Forces 13 101 9 [2,1,0,0,0,0,0,5,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step45061 : Forces 13 101 9 [2,1,8,0,0,0,0,5,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x294a1e6962108)] ?_
  decide +kernel

theorem step45062 : Forces 13 101 9 [2,1,0,8,0,0,0,5,7,0,6,4] [] Required := by
  refine priced 9998 [(725,p 0x32629231482a9a239482c518828c2),(289,p 0x3262922d482699e31482c518828c2),(145,p 0x1729492689a294824418820c2)] ?_
  decide +kernel

theorem step45063 : Forces 13 101 9 [2,1,0,0,8,0,0,5,7,0,6,4] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step92945 : Forces 13 101 10 [2,1,0,0,0,8,0,5,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92946 : Forces 13 101 10 [2,1,9,0,0,8,0,5,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237865 : Forces 13 101 12 [2,1,0,9,0,8,0,5,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237866 : Forces 13 101 12 [2,1,11,9,0,8,0,5,7,0,6,4] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step237867 : Forces 13 101 12 [2,1,0,9,11,8,0,5,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step395945 : Forces 13 101 14 [2,1,0,9,0,8,11,5,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step395946 : Forces 13 101 14 [2,1,13,9,0,8,11,5,7,0,6,4] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step395947 : Forces 13 101 14 [2,1,0,9,13,8,11,5,7,0,6,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2)] ?_
  decide +kernel

theorem step395948 : Forces 13 101 14 [2,1,0,9,0,8,11,5,7,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step333200 : Forces 13 101 13 [2,1,0,9,0,8,11,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step395945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395946⟩, True.intro⟩, step395947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237868 : Forces 13 101 12 [2,1,0,9,0,8,11,5,7,0,6,4] [] Required := by
  refine advance 7 9 ?_ step333200
  decide +kernel

theorem step237869 : Forces 13 101 12 [2,1,0,9,0,8,0,5,7,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155965 : Forces 13 101 11 [2,1,0,9,0,8,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step237865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237866⟩, True.intro⟩, step237867⟩, True.intro⟩, step237868⟩, True.intro⟩, True.intro⟩, step237869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92947 : Forces 13 101 10 [2,1,0,9,0,8,0,5,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155965
  decide +kernel

theorem step92948 : Forces 13 101 10 [2,1,0,0,9,8,0,5,7,0,6,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d34618828c2),(1,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step92949 : Forces 13 101 10 [2,1,0,0,0,8,9,5,7,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92950 : Forces 13 101 10 [2,1,0,0,0,8,0,5,7,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45064 : Forces 13 101 9 [2,1,0,0,0,8,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step92945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92946⟩, step92947⟩, step92948⟩, True.intro⟩, step92949⟩, True.intro⟩, True.intro⟩, step92950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45065 : Forces 13 101 9 [2,1,0,0,0,0,8,5,7,0,6,4] [] Required := by
  refine priced 9999 [(278,p 0x326292314816a3934cf2c518828c2),(139,p 0x326292314816a39344f2c518828c2),(416,p 0x3262922d4814a39344f2c518828c2),(278,p 0xc96a4933cb24418820c2),(278,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step45066 : Forces 13 101 9 [2,1,0,0,0,0,0,5,7,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step19950 : Forces 13 101 8 [2,1,0,0,0,0,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step45060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45061⟩, step45062⟩, step45063⟩, step45064⟩, step45065⟩, True.intro⟩, True.intro⟩, step45066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45067 : Forces 13 101 9 [2,1,0,0,0,0,0,5,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step45068 : Forces 13 101 9 [2,1,8,0,0,0,0,5,0,7,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1729282279a58841842082102),(666,p 0x1525282279a58841842082102),(667,p 0x1525282279a2908),(667,p 0x1325282279a2908),(666,p 0x1325282279a2108)] ?_
  decide +kernel

theorem step92951 : Forces 13 101 10 [2,1,0,8,0,0,0,5,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step92952 : Forces 13 101 10 [2,1,9,8,0,0,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92953 : Forces 13 101 10 [2,1,0,8,9,0,0,5,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step237870 : Forces 13 101 12 [2,1,0,8,0,9,0,5,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237871 : Forces 13 101 12 [2,1,11,8,0,9,0,5,0,7,6,4] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step333201 : Forces 13 101 13 [2,1,0,8,11,9,0,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333202 : Forces 13 101 13 [2,1,12,8,11,9,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333203 : Forces 13 101 13 [2,1,0,8,11,9,12,5,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step333204 : Forces 13 101 13 [2,1,0,8,11,9,0,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237872 : Forces 13 101 12 [2,1,0,8,11,9,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step333201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333203⟩, True.intro⟩, step333204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333205 : Forces 13 101 13 [2,1,0,8,0,9,11,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333206 : Forces 13 101 13 [2,1,12,8,0,9,11,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333207 : Forces 13 101 13 [2,1,0,8,12,9,11,5,0,7,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step333208 : Forces 13 101 13 [2,1,0,8,0,9,11,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237873 : Forces 13 101 12 [2,1,0,8,0,9,11,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step333205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333206⟩, True.intro⟩, step333207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237874 : Forces 13 101 12 [2,1,0,8,0,9,0,5,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155966 : Forces 13 101 11 [2,1,0,8,0,9,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step237870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237871⟩, True.intro⟩, step237872⟩, True.intro⟩, step237873⟩, True.intro⟩, step237874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92954 : Forces 13 101 10 [2,1,0,8,0,9,0,5,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155966
  decide +kernel

theorem step237875 : Forces 13 101 12 [2,1,0,8,0,0,9,5,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step237876 : Forces 13 101 12 [2,1,11,8,0,0,9,5,0,7,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step333209 : Forces 13 101 13 [2,1,0,8,11,0,9,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333210 : Forces 13 101 13 [2,1,12,8,11,0,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443270 : Forces 13 101 16 [2,1,0,8,11,12,9,5,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443271 : Forces 13 101 16 [2,1,15,8,11,12,9,5,0,7,6,4] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step443272 : Forces 13 101 16 [2,1,0,8,11,12,9,5,15,7,6,4] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step429073 : Forces 13 101 15 [2,1,0,8,11,12,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step443270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395949 : Forces 13 101 14 [2,1,0,8,11,12,9,5,0,7,6,4] [] Required := by
  refine advance 6 8 ?_ step429073
  decide +kernel

theorem step333211 : Forces 13 101 13 [2,1,0,8,11,12,9,5,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395949
  decide +kernel

theorem step333212 : Forces 13 101 13 [2,1,0,8,11,0,9,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237877 : Forces 13 101 12 [2,1,0,8,11,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step333209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333210⟩, True.intro⟩, True.intro⟩, step333211⟩, True.intro⟩, True.intro⟩, step333212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333213 : Forces 13 101 13 [2,1,0,8,0,11,9,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333214 : Forces 13 101 13 [2,1,12,8,0,11,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333215 : Forces 13 101 13 [2,1,0,8,12,11,9,5,0,7,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step333216 : Forces 13 101 13 [2,1,0,8,0,11,9,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237878 : Forces 13 101 12 [2,1,0,8,0,11,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step333213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333214⟩, True.intro⟩, step333215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237879 : Forces 13 101 12 [2,1,0,8,0,0,9,5,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step155967 : Forces 13 101 11 [2,1,0,8,0,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step237875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237876⟩, True.intro⟩, step237877⟩, step237878⟩, True.intro⟩, True.intro⟩, step237879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92955 : Forces 13 101 10 [2,1,0,8,0,0,9,5,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155967
  decide +kernel

theorem step92956 : Forces 13 101 10 [2,1,0,8,0,0,0,5,9,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45069 : Forces 13 101 9 [2,1,0,8,0,0,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step92951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92952⟩, True.intro⟩, step92953⟩, step92954⟩, step92955⟩, True.intro⟩, step92956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92957 : Forces 13 101 10 [2,1,0,0,8,0,0,5,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step92958 : Forces 13 101 10 [2,1,9,0,8,0,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92959 : Forces 13 101 10 [2,1,0,9,8,0,0,5,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step92960 : Forces 13 101 10 [2,1,0,0,8,9,0,5,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step237880 : Forces 13 101 12 [2,1,0,0,8,0,9,5,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237881 : Forces 13 101 12 [2,1,11,0,8,0,9,5,0,7,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step333217 : Forces 13 101 13 [2,1,0,11,8,0,9,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333218 : Forces 13 101 13 [2,1,12,11,8,0,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443273 : Forces 13 101 16 [2,1,0,11,8,12,9,5,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443274 : Forces 13 101 16 [2,1,15,11,8,12,9,5,0,7,6,4] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step443275 : Forces 13 101 16 [2,1,0,11,8,12,9,5,15,7,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step429074 : Forces 13 101 15 [2,1,0,11,8,12,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step443273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395950 : Forces 13 101 14 [2,1,0,11,8,12,9,5,0,7,6,4] [] Required := by
  refine advance 6 8 ?_ step429074
  decide +kernel

theorem step333219 : Forces 13 101 13 [2,1,0,11,8,12,9,5,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395950
  decide +kernel

theorem step333220 : Forces 13 101 13 [2,1,0,11,8,0,9,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237882 : Forces 13 101 12 [2,1,0,11,8,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step333217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333218⟩, True.intro⟩, True.intro⟩, step333219⟩, True.intro⟩, True.intro⟩, step333220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333221 : Forces 13 101 13 [2,1,0,0,8,11,9,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step333222 : Forces 13 101 13 [2,1,12,0,8,11,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333223 : Forces 13 101 13 [2,1,0,12,8,11,9,5,0,7,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step333224 : Forces 13 101 13 [2,1,0,0,8,11,9,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237883 : Forces 13 101 12 [2,1,0,0,8,11,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step333221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333222⟩, step333223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237884 : Forces 13 101 12 [2,1,0,0,8,0,9,5,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step155968 : Forces 13 101 11 [2,1,0,0,8,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step237880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237881⟩, step237882⟩, True.intro⟩, step237883⟩, True.intro⟩, True.intro⟩, step237884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92961 : Forces 13 101 10 [2,1,0,0,8,0,9,5,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155968
  decide +kernel

theorem step92962 : Forces 13 101 10 [2,1,0,0,8,0,0,5,9,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step45070 : Forces 13 101 9 [2,1,0,0,8,0,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step92957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92958⟩, step92959⟩, True.intro⟩, step92960⟩, step92961⟩, True.intro⟩, step92962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92963 : Forces 13 101 10 [2,1,0,0,0,8,0,5,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92964 : Forces 13 101 10 [2,1,9,0,0,8,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237885 : Forces 13 101 12 [2,1,0,9,0,8,0,5,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237886 : Forces 13 101 12 [2,1,11,9,0,8,0,5,0,7,6,4] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step333225 : Forces 13 101 13 [2,1,0,9,11,8,0,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333226 : Forces 13 101 13 [2,1,12,9,11,8,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step333227 : Forces 13 101 13 [2,1,0,9,11,8,12,5,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step333228 : Forces 13 101 13 [2,1,0,9,11,8,0,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237887 : Forces 13 101 12 [2,1,0,9,11,8,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step333225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333227⟩, True.intro⟩, step333228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333229 : Forces 13 101 13 [2,1,0,9,0,8,11,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333230 : Forces 13 101 13 [2,1,12,9,0,8,11,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429075 : Forces 13 101 15 [2,1,0,9,12,8,11,5,0,7,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429076 : Forces 13 101 15 [2,1,14,9,12,8,11,5,0,7,6,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429077 : Forces 13 101 15 [2,1,0,9,12,8,11,5,14,7,6,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step395951 : Forces 13 101 14 [2,1,0,9,12,8,11,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step429075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333231 : Forces 13 101 13 [2,1,0,9,12,8,11,5,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395951
  decide +kernel

theorem step333232 : Forces 13 101 13 [2,1,0,9,0,8,11,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step237888 : Forces 13 101 12 [2,1,0,9,0,8,11,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step333229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333230⟩, True.intro⟩, step333231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237889 : Forces 13 101 12 [2,1,0,9,0,8,0,5,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step155969 : Forces 13 101 11 [2,1,0,9,0,8,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step237885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237886⟩, True.intro⟩, step237887⟩, True.intro⟩, step237888⟩, True.intro⟩, step237889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92965 : Forces 13 101 10 [2,1,0,9,0,8,0,5,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155969
  decide +kernel

theorem step92966 : Forces 13 101 10 [2,1,0,0,9,8,0,5,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step92967 : Forces 13 101 10 [2,1,0,0,0,8,9,5,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step92968 : Forces 13 101 10 [2,1,0,0,0,8,0,5,9,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45071 : Forces 13 101 9 [2,1,0,0,0,8,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step92963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92964⟩, step92965⟩, step92966⟩, True.intro⟩, step92967⟩, True.intro⟩, step92968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45072 : Forces 13 101 9 [2,1,0,0,0,0,8,5,0,7,6,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step45073 : Forces 13 101 9 [2,1,0,0,0,0,0,5,8,7,6,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step19951 : Forces 13 101 8 [2,1,0,0,0,0,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step45067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45068⟩, step45069⟩, step45070⟩, step45071⟩, step45072⟩, True.intro⟩, step45073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9020 : Forces 13 101 7 [2,1,0,0,0,0,0,0,5,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step9021 : Forces 13 101 7 [2,1,6,0,0,0,0,0,5,0,0,4] [] Required := by
  refine priced 10002 [(31,p 0x1964c524caeaa678c41862083102),(808,p 0x1964c524aa689e58a41852082902),(124,p 0x1964c524aa689e58841842082102),(31,p 0x1964b5249a679e58841842082102),(124,p 0x1964b5249a679a58841842082102),(435,p 0x195ca5249a279a48841842082102),(1025,p 0x19294a2679e314a)] ?_
  decide +kernel

theorem step9022 : Forces 13 101 7 [2,1,0,6,0,0,0,0,5,0,0,4] [] Required := by
  refine priced 9997 [(588,p 0x1964c524baa99e39482c518828c2),(588,p 0x1964c524ba699e39482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

theorem step19952 : Forces 13 101 8 [2,1,0,0,6,0,0,0,5,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19953 : Forces 13 101 8 [2,1,7,0,6,0,0,0,5,0,0,4] [] Required := by
  refine priced 10 [(1,p 0xcb262925534c831468a41852082902),(1,p 0x32a94a4913c63182108),(1,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step19954 : Forces 13 101 8 [2,1,0,7,6,0,0,0,5,0,0,4] [] Required := by
  refine priced 10004 [(61,p 0xcb262926534c8314398834618828c2),(854,p 0xcb262926534c831439882c518828c2),(61,p 0xcb2629255344731439882c518828c2),(122,p 0xcb262925513c731439882c518828c2),(243,p 0x1954a52479a318a)] ?_
  decide +kernel

theorem step45074 : Forces 13 101 9 [2,1,0,0,6,7,0,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step45075 : Forces 13 101 9 [2,1,8,0,6,7,0,0,5,0,0,4] [] Required := by
  refine priced 9999 [(355,p 0x659314932a94730939468c41862083102),(59,p 0x659314932a94730939468c41862082902),(355,p 0x65931492e990730739468c41862082902),(474,p 0x32b94a4933c73982108),(710,p 0xc94a5113c73982108),(473,p 0x64a52889e39cc)] ?_
  decide +kernel

theorem step45076 : Forces 13 101 9 [2,1,0,8,6,7,0,0,5,0,0,4] [] Required := by
  refine priced 9998 [(500,p 0x659314932a94730939441c834618830c2),(333,p 0x65931492e992730839439c834618830c2),(500,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step45077 : Forces 13 101 9 [2,1,0,0,6,7,8,0,5,0,0,4] [] Required := by
  refine priced 10003 [(333,p 0x659314932520e290612828f34618830c2),(334,p 0x65931492e520e250612828f34618830c2),(666,p 0x1964b524990838b1c318818c2)] ?_
  decide +kernel

theorem step45078 : Forces 13 101 9 [2,1,0,0,6,7,0,8,5,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step45079 : Forces 13 101 9 [2,1,0,0,6,7,0,0,5,8,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step92969 : Forces 13 101 10 [2,1,0,0,6,7,0,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step92970 : Forces 13 101 10 [2,1,9,0,6,7,0,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92971 : Forces 13 101 10 [2,1,0,9,6,7,0,0,5,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839439c834618830c2),(834,p 0x294a2239ce),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step155970 : Forces 13 101 11 [2,1,0,0,6,7,9,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155971 : Forces 13 101 11 [2,1,10,0,6,7,9,0,5,0,8,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step155972 : Forces 13 101 11 [2,1,0,10,6,7,9,0,5,0,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step155973 : Forces 13 101 11 [2,1,0,0,6,7,9,10,5,0,8,4] [] Required := by
  refine priced 9996 [(312,p 0x326292314816a38f34618828c2),(625,p 0x326292314814a38f2c518828c2),(313,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step155974 : Forces 13 101 11 [2,1,0,0,6,7,9,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step92972 : Forces 13 101 10 [2,1,0,0,6,7,9,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step155970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155971⟩, step155972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155973⟩, True.intro⟩, step155974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92973 : Forces 13 101 10 [2,1,0,0,6,7,0,9,5,0,8,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d34618828c2),(1,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step92974 : Forces 13 101 10 [2,1,0,0,6,7,0,0,5,9,8,4] [] Required := by
  refine priced 10003 [(417,p 0x65524e610728f34618830c2),(833,p 0x5511ce60e728d1c318818c2),(417,p 0x4d11ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step45080 : Forces 13 101 9 [2,1,0,0,6,7,0,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step92969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92970⟩, step92971⟩, True.intro⟩, True.intro⟩, step92972⟩, step92973⟩, True.intro⟩, step92974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19955 : Forces 13 101 8 [2,1,0,0,6,7,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step45074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45075⟩, step45076⟩, True.intro⟩, True.intro⟩, step45077⟩, step45078⟩, True.intro⟩, step45079⟩, step45080⟩, True.intro⟩
  decide +kernel

theorem step45081 : Forces 13 101 9 [2,1,0,0,6,0,7,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step45082 : Forces 13 101 9 [2,1,8,0,6,0,7,0,5,0,0,4] [] Required := by
  refine priced 10000 [(556,p 0x65931492a520e4c831468a41852082902),(277,p 0x65931492a4a0e4c831468a41852082902),(278,p 0x65931492a4a0e44731468a41852082902),(1111,p 0xc94a508420318c),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step45083 : Forces 13 101 9 [2,1,0,8,6,0,7,0,5,0,0,4] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(577,p 0x6593149324a0e4c831439882c518828c2),(321,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step92975 : Forces 13 101 10 [2,1,0,0,6,8,7,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step92976 : Forces 13 101 10 [2,1,9,0,6,8,7,0,5,0,0,4] [] Required := by
  refine priced 10003 [(488,p 0x32c98a497290712830941478e41872083902),(1219,p 0xcae52924c841c2108),(976,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step92977 : Forces 13 101 10 [2,1,0,9,6,8,7,0,5,0,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step92978 : Forces 13 101 10 [2,1,0,0,6,8,7,9,5,0,0,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step92979 : Forces 13 101 10 [2,1,0,0,6,8,7,0,5,9,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step155975 : Forces 13 101 11 [2,1,0,0,6,8,7,0,5,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155976 : Forces 13 101 11 [2,1,10,0,6,8,7,0,5,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155977 : Forces 13 101 11 [2,1,0,10,6,8,7,0,5,0,9,4] [] Required := by
  refine priced 20 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x32629254941c4a0c24418820c2),(1,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step155978 : Forces 13 101 11 [2,1,0,0,6,8,7,10,5,0,9,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step155979 : Forces 13 101 11 [2,1,0,0,6,8,7,0,5,10,9,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step92980 : Forces 13 101 10 [2,1,0,0,6,8,7,0,5,0,9,4] [] Required := by
  refine splitGap ?_ step155975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155976⟩, step155977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155978⟩, True.intro⟩, step155979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45084 : Forces 13 101 9 [2,1,0,0,6,8,7,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step92975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92976⟩, step92977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92978⟩, True.intro⟩, step92979⟩, step92980⟩, True.intro⟩
  decide +kernel

theorem step45085 : Forces 13 101 9 [2,1,0,0,6,0,7,8,5,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step45086 : Forces 13 101 9 [2,1,0,0,6,0,7,0,5,8,0,4] [] Required := by
  refine priced 10003 [(575,p 0x64c5a862d25ca41c990628f2c518828c2),(230,p 0x64c5a862d254a41c88e628f2c518828c2),(115,p 0x64c5a862d254941c78e628b24418820c2),(689,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step92981 : Forces 13 101 10 [2,1,0,0,6,0,7,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92982 : Forces 13 101 10 [2,1,9,0,6,0,7,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92983 : Forces 13 101 10 [2,1,0,9,6,0,7,0,5,0,8,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155980 : Forces 13 101 11 [2,1,0,0,6,9,7,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155981 : Forces 13 101 11 [2,1,10,0,6,9,7,0,5,0,8,4] [] Required := by
  refine priced 10004 [(667,p 0xc98a499290712830941478c41862083102),(1333,p 0xa94a4884202108),(667,p 0xa5284210)] ?_
  decide +kernel

theorem step155982 : Forces 13 101 11 [2,1,0,10,6,9,7,0,5,0,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step155983 : Forces 13 101 11 [2,1,0,0,6,9,7,10,5,0,8,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step155984 : Forces 13 101 11 [2,1,0,0,6,9,7,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step92984 : Forces 13 101 10 [2,1,0,0,6,9,7,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step155980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155981⟩, step155982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155983⟩, True.intro⟩, step155984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92985 : Forces 13 101 10 [2,1,0,0,6,0,7,9,5,0,8,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step92986 : Forces 13 101 10 [2,1,0,0,6,0,7,0,5,9,8,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45087 : Forces 13 101 9 [2,1,0,0,6,0,7,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step92981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92982⟩, step92983⟩, True.intro⟩, step92984⟩, True.intro⟩, step92985⟩, True.intro⟩, step92986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19956 : Forces 13 101 8 [2,1,0,0,6,0,7,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step45081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45082⟩, step45083⟩, True.intro⟩, step45084⟩, True.intro⟩, step45085⟩, True.intro⟩, step45086⟩, step45087⟩, True.intro⟩
  decide +kernel

theorem step19957 : Forces 13 101 8 [2,1,0,0,6,0,0,7,5,0,0,4] [] Required := by
  refine priced 204 [(3,p 0xcb2629231482ea92628f34618830c2),(4,p 0xcb2629231482ea92628d34618830c2),(3,p 0xcb2629231482a992628d34618830c2),(9,p 0xcb2629231482a990628d2c518828c2),(1,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step19958 : Forces 13 101 8 [2,1,0,0,6,0,0,0,5,7,0,4] [] Required := by
  refine priced 10000 [(263,p 0xc98b50c5a4caa990628f34618828c2),(263,p 0xc98b50c5a4caa990628f2c518828c2),(527,p 0xc98b50c5a4aa678e628d24418820c2),(526,p 0xc98b50b5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step45088 : Forces 13 101 9 [2,1,0,0,6,0,0,0,5,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45089 : Forces 13 101 9 [2,1,8,0,6,0,0,0,5,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step45090 : Forces 13 101 9 [2,1,0,8,6,0,0,0,5,0,7,4] [] Required := by
  refine priced 9999 [(833,p 0x3262926534c831439882c518828c2),(278,p 0x32629255344731439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step92987 : Forces 13 101 10 [2,1,0,0,6,8,0,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step92988 : Forces 13 101 10 [2,1,9,0,6,8,0,0,5,0,7,4] [] Required := by
  refine priced 10000 [(625,p 0x19314932a92730939478c41862083102),(208,p 0x1931492698e730739458841842082102),(834,p 0xb94a4933c73982108),(416,p 0x39ce)] ?_
  decide +kernel

theorem step92989 : Forces 13 101 10 [2,1,0,9,6,8,0,0,5,0,7,4] [] Required := by
  refine priced 10005 [(435,p 0x19314932a92730939439c834618830c2),(435,p 0x19314932a92730839439c834618828c2),(869,p 0xa52839ce)] ?_
  decide +kernel

theorem step155985 : Forces 13 101 11 [2,1,0,0,6,8,9,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155986 : Forces 13 101 11 [2,1,10,0,6,8,9,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155987 : Forces 13 101 11 [2,1,0,10,6,8,9,0,5,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step155988 : Forces 13 101 11 [2,1,0,0,6,8,9,10,5,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0x326292314816a38f34618828c2),(625,p 0x326292314814a38f2c518828c2),(313,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step155989 : Forces 13 101 11 [2,1,0,0,6,8,9,0,5,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step92990 : Forces 13 101 10 [2,1,0,0,6,8,9,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step155985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155986⟩, step155987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155988⟩, True.intro⟩, step155989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92991 : Forces 13 101 10 [2,1,0,0,6,8,0,9,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step92992 : Forces 13 101 10 [2,1,0,0,6,8,0,0,5,9,7,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step45091 : Forces 13 101 9 [2,1,0,0,6,8,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step92987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92988⟩, step92989⟩, True.intro⟩, True.intro⟩, step92990⟩, step92991⟩, True.intro⟩, step92992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92993 : Forces 13 101 10 [2,1,0,0,6,0,8,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92994 : Forces 13 101 10 [2,1,9,0,6,0,8,0,5,0,7,4] [] Required := by
  refine priced 9999 [(333,p 0x19314932520e4c931478c41862082902),(667,p 0x1931492a4a0e44731468a41852082902),(2000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step92995 : Forces 13 101 10 [2,1,0,9,6,0,8,0,5,0,7,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155990 : Forces 13 101 11 [2,1,0,0,6,9,8,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155991 : Forces 13 101 11 [2,1,10,0,6,9,8,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333233 : Forces 13 101 13 [2,1,0,10,6,9,8,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333234 : Forces 13 101 13 [2,1,12,10,6,9,8,0,5,0,7,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step333235 : Forces 13 101 13 [2,1,0,10,6,9,8,12,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step333236 : Forces 13 101 13 [2,1,0,10,6,9,8,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step237890 : Forces 13 101 12 [2,1,0,10,6,9,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step333233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333235⟩, True.intro⟩, step333236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155992 : Forces 13 101 11 [2,1,0,10,6,9,8,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step237890
  decide +kernel

theorem step155993 : Forces 13 101 11 [2,1,0,0,6,9,8,10,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step155994 : Forces 13 101 11 [2,1,0,0,6,9,8,0,5,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step92996 : Forces 13 101 10 [2,1,0,0,6,9,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step155990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155991⟩, step155992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155993⟩, True.intro⟩, step155994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92997 : Forces 13 101 10 [2,1,0,0,6,0,8,9,5,0,7,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step92998 : Forces 13 101 10 [2,1,0,0,6,0,8,0,5,9,7,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45092 : Forces 13 101 9 [2,1,0,0,6,0,8,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step92993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92994⟩, step92995⟩, True.intro⟩, step92996⟩, True.intro⟩, step92997⟩, True.intro⟩, step92998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45093 : Forces 13 101 9 [2,1,0,0,6,0,0,8,5,0,7,4] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step45094 : Forces 13 101 9 [2,1,0,0,6,0,0,0,5,8,7,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19959 : Forces 13 101 8 [2,1,0,0,6,0,0,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step45088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45089⟩, step45090⟩, True.intro⟩, step45091⟩, step45092⟩, step45093⟩, True.intro⟩, step45094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9023 : Forces 13 101 7 [2,1,0,0,6,0,0,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step19952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19953⟩, step19954⟩, True.intro⟩, step19955⟩, step19956⟩, step19957⟩, True.intro⟩, step19958⟩, step19959⟩, True.intro⟩
  decide +kernel

end Pure13L101

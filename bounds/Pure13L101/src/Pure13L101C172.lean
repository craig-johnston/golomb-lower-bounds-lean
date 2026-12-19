import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24461 : Forces 13 101 9 [1,2,0,6,7,0,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step24462 : Forces 13 101 9 [1,2,8,6,7,0,0,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step106077 : Forces 13 101 11 [1,2,0,6,7,8,0,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step106078 : Forces 13 101 11 [1,2,10,6,7,8,0,0,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step171194 : Forces 13 101 12 [1,2,0,6,7,8,10,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171195 : Forces 13 101 12 [1,2,11,6,7,8,10,0,0,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step171196 : Forces 13 101 12 [1,2,0,6,7,8,10,11,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step258853 : Forces 13 101 13 [1,2,0,6,7,8,10,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258854 : Forces 13 101 13 [1,2,12,6,7,8,10,0,11,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step258855 : Forces 13 101 13 [1,2,0,6,7,8,10,12,11,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step258856 : Forces 13 101 13 [1,2,0,6,7,8,10,0,11,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step171197 : Forces 13 101 12 [1,2,0,6,7,8,10,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step258853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258855⟩, True.intro⟩, step258856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258857 : Forces 13 101 13 [1,2,0,6,7,8,10,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step258858 : Forces 13 101 13 [1,2,12,6,7,8,10,0,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step405089 : Forces 13 101 15 [1,2,0,6,7,8,10,12,0,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405090 : Forces 13 101 15 [1,2,14,6,7,8,10,12,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step405091 : Forces 13 101 15 [1,2,0,6,7,8,10,12,14,11,5,4] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step351560 : Forces 13 101 14 [1,2,0,6,7,8,10,12,0,11,5,4] [] Required := by
  refine splitGap ?_ step405089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258859 : Forces 13 101 13 [1,2,0,6,7,8,10,12,0,11,5,4] [] Required := by
  refine advance 3 5 ?_ step351560
  decide +kernel

theorem step405092 : Forces 13 101 15 [1,2,0,6,7,8,10,0,12,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405093 : Forces 13 101 15 [1,2,14,6,7,8,10,0,12,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step405094 : Forces 13 101 15 [1,2,0,6,7,8,10,14,12,11,5,4] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step351561 : Forces 13 101 14 [1,2,0,6,7,8,10,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step405092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258860 : Forces 13 101 13 [1,2,0,6,7,8,10,0,12,11,5,4] [] Required := by
  refine advance 3 5 ?_ step351561
  decide +kernel

theorem step171198 : Forces 13 101 12 [1,2,0,6,7,8,10,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step258857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258859⟩, step258860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106079 : Forces 13 101 11 [1,2,0,6,7,8,10,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171196⟩, step171197⟩, step171198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171199 : Forces 13 101 12 [1,2,0,6,7,8,0,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171200 : Forces 13 101 12 [1,2,11,6,7,8,0,10,0,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step171201 : Forces 13 101 12 [1,2,0,6,7,8,11,10,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step171202 : Forces 13 101 12 [1,2,0,6,7,8,0,10,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step258861 : Forces 13 101 13 [1,2,0,6,7,8,0,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258862 : Forces 13 101 13 [1,2,12,6,7,8,0,10,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step258863 : Forces 13 101 13 [1,2,0,6,7,8,12,10,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step405095 : Forces 13 101 15 [1,2,0,6,7,8,0,10,12,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405096 : Forces 13 101 15 [1,2,14,6,7,8,0,10,12,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step405097 : Forces 13 101 15 [1,2,0,6,7,8,14,10,12,11,5,4] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step351562 : Forces 13 101 14 [1,2,0,6,7,8,0,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step405095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258864 : Forces 13 101 13 [1,2,0,6,7,8,0,10,12,11,5,4] [] Required := by
  refine advance 3 5 ?_ step351562
  decide +kernel

theorem step171203 : Forces 13 101 12 [1,2,0,6,7,8,0,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step258861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258863⟩, True.intro⟩, step258864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106080 : Forces 13 101 11 [1,2,0,6,7,8,0,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171201⟩, True.intro⟩, step171202⟩, step171203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171204 : Forces 13 101 12 [1,2,0,6,7,8,0,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171205 : Forces 13 101 12 [1,2,11,6,7,8,0,0,10,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step258865 : Forces 13 101 13 [1,2,0,6,7,8,11,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258866 : Forces 13 101 13 [1,2,12,6,7,8,11,0,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step258867 : Forces 13 101 13 [1,2,0,6,7,8,11,12,10,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step258868 : Forces 13 101 13 [1,2,0,6,7,8,11,0,10,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step171206 : Forces 13 101 12 [1,2,0,6,7,8,11,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step258865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258867⟩, True.intro⟩, step258868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171207 : Forces 13 101 12 [1,2,0,6,7,8,0,11,10,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step171208 : Forces 13 101 12 [1,2,0,6,7,8,0,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step106081 : Forces 13 101 11 [1,2,0,6,7,8,0,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171206⟩, step171207⟩, True.intro⟩, step171208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106082 : Forces 13 101 11 [1,2,0,6,7,8,0,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step54930 : Forces 13 101 10 [1,2,0,6,7,8,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106079⟩, step106080⟩, step106081⟩, step106082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24463 : Forces 13 101 9 [1,2,0,6,7,8,0,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54930
  decide +kernel

theorem step106083 : Forces 13 101 11 [1,2,0,6,7,0,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step106084 : Forces 13 101 11 [1,2,10,6,7,0,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step171209 : Forces 13 101 12 [1,2,0,6,7,10,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step171210 : Forces 13 101 12 [1,2,11,6,7,10,8,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step258869 : Forces 13 101 13 [1,2,0,6,7,10,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258870 : Forces 13 101 13 [1,2,12,6,7,10,8,11,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step258871 : Forces 13 101 13 [1,2,0,6,7,10,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258872 : Forces 13 101 13 [1,2,0,6,7,10,8,11,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171211 : Forces 13 101 12 [1,2,0,6,7,10,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step258869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258871⟩, step258872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258873 : Forces 13 101 13 [1,2,0,6,7,10,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258874 : Forces 13 101 13 [1,2,12,6,7,10,8,0,11,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step258875 : Forces 13 101 13 [1,2,0,6,7,10,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258876 : Forces 13 101 13 [1,2,0,6,7,10,8,0,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171212 : Forces 13 101 12 [1,2,0,6,7,10,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step258873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258875⟩, True.intro⟩, step258876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258877 : Forces 13 101 13 [1,2,0,6,7,10,8,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step258878 : Forces 13 101 13 [1,2,12,6,7,10,8,0,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step258879 : Forces 13 101 13 [1,2,0,6,7,10,8,12,0,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step258880 : Forces 13 101 13 [1,2,0,6,7,10,8,0,12,11,5,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step171213 : Forces 13 101 12 [1,2,0,6,7,10,8,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step258877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258879⟩, step258880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106085 : Forces 13 101 11 [1,2,0,6,7,10,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step171209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171211⟩, step171212⟩, step171213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171214 : Forces 13 101 12 [1,2,0,6,7,0,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171215 : Forces 13 101 12 [1,2,11,6,7,0,8,10,0,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step171216 : Forces 13 101 12 [1,2,0,6,7,11,8,10,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step258881 : Forces 13 101 13 [1,2,0,6,7,0,8,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step258882 : Forces 13 101 13 [1,2,12,6,7,0,8,10,11,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step405098 : Forces 13 101 15 [1,2,0,6,7,12,8,10,11,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405099 : Forces 13 101 15 [1,2,14,6,7,12,8,10,11,0,5,4] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step405100 : Forces 13 101 15 [1,2,0,6,7,12,8,10,11,14,5,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step351563 : Forces 13 101 14 [1,2,0,6,7,12,8,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step405098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258883 : Forces 13 101 13 [1,2,0,6,7,12,8,10,11,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351563
  decide +kernel

theorem step258884 : Forces 13 101 13 [1,2,0,6,7,0,8,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171217 : Forces 13 101 12 [1,2,0,6,7,0,8,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step258881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258882⟩, True.intro⟩, True.intro⟩, step258883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258885 : Forces 13 101 13 [1,2,0,6,7,0,8,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step258886 : Forces 13 101 13 [1,2,12,6,7,0,8,10,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step258887 : Forces 13 101 13 [1,2,0,6,7,12,8,10,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step405101 : Forces 13 101 15 [1,2,0,6,7,0,8,10,12,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405102 : Forces 13 101 15 [1,2,14,6,7,0,8,10,12,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step405103 : Forces 13 101 15 [1,2,0,6,7,14,8,10,12,11,5,4] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step351564 : Forces 13 101 14 [1,2,0,6,7,0,8,10,12,11,5,4] [] Required := by
  refine splitGap ?_ step405101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405102⟩, True.intro⟩, True.intro⟩, step405103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258888 : Forces 13 101 13 [1,2,0,6,7,0,8,10,12,11,5,4] [] Required := by
  refine advance 3 5 ?_ step351564
  decide +kernel

theorem step171218 : Forces 13 101 12 [1,2,0,6,7,0,8,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step258885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258886⟩, True.intro⟩, True.intro⟩, step258887⟩, True.intro⟩, True.intro⟩, step258888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106086 : Forces 13 101 11 [1,2,0,6,7,0,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step171214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171215⟩, True.intro⟩, True.intro⟩, step171216⟩, True.intro⟩, True.intro⟩, step171217⟩, step171218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171219 : Forces 13 101 12 [1,2,0,6,7,0,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171220 : Forces 13 101 12 [1,2,11,6,7,0,8,0,10,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step258889 : Forces 13 101 13 [1,2,0,6,7,11,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258890 : Forces 13 101 13 [1,2,12,6,7,11,8,0,10,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step405104 : Forces 13 101 15 [1,2,0,6,7,11,8,12,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405105 : Forces 13 101 15 [1,2,14,6,7,11,8,12,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step405106 : Forces 13 101 15 [1,2,0,6,7,11,8,12,10,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step351565 : Forces 13 101 14 [1,2,0,6,7,11,8,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step405104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258891 : Forces 13 101 13 [1,2,0,6,7,11,8,12,10,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351565
  decide +kernel

theorem step405107 : Forces 13 101 15 [1,2,0,6,7,11,8,0,10,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405108 : Forces 13 101 15 [1,2,14,6,7,11,8,0,10,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step405109 : Forces 13 101 15 [1,2,0,6,7,11,8,14,10,12,5,4] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step351566 : Forces 13 101 14 [1,2,0,6,7,11,8,0,10,12,5,4] [] Required := by
  refine splitGap ?_ step405107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258892 : Forces 13 101 13 [1,2,0,6,7,11,8,0,10,12,5,4] [] Required := by
  refine advance 3 5 ?_ step351566
  decide +kernel

theorem step171221 : Forces 13 101 12 [1,2,0,6,7,11,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step258889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258891⟩, True.intro⟩, step258892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258893 : Forces 13 101 13 [1,2,0,6,7,0,8,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step258894 : Forces 13 101 13 [1,2,12,6,7,0,8,11,10,0,5,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step258895 : Forces 13 101 13 [1,2,0,6,7,12,8,11,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step258896 : Forces 13 101 13 [1,2,0,6,7,0,8,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step171222 : Forces 13 101 12 [1,2,0,6,7,0,8,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step258893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258894⟩, True.intro⟩, True.intro⟩, step258895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258897 : Forces 13 101 13 [1,2,0,6,7,0,8,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step258898 : Forces 13 101 13 [1,2,12,6,7,0,8,0,10,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step258899 : Forces 13 101 13 [1,2,0,6,7,12,8,0,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step258900 : Forces 13 101 13 [1,2,0,6,7,0,8,12,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step171223 : Forces 13 101 12 [1,2,0,6,7,0,8,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step258897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258898⟩, True.intro⟩, True.intro⟩, step258899⟩, True.intro⟩, step258900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106087 : Forces 13 101 11 [1,2,0,6,7,0,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step171219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171220⟩, True.intro⟩, True.intro⟩, step171221⟩, True.intro⟩, step171222⟩, True.intro⟩, step171223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171224 : Forces 13 101 12 [1,2,0,6,7,0,8,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171225 : Forces 13 101 12 [1,2,11,6,7,0,8,0,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step171226 : Forces 13 101 12 [1,2,0,6,7,11,8,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step171227 : Forces 13 101 12 [1,2,0,6,7,0,8,11,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step258901 : Forces 13 101 13 [1,2,0,6,7,0,8,0,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step258902 : Forces 13 101 13 [1,2,12,6,7,0,8,0,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step258903 : Forces 13 101 13 [1,2,0,6,7,12,8,0,11,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step405110 : Forces 13 101 15 [1,2,0,6,7,0,8,12,11,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405111 : Forces 13 101 15 [1,2,14,6,7,0,8,12,11,10,5,4] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step405112 : Forces 13 101 15 [1,2,0,6,7,14,8,12,11,10,5,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step351567 : Forces 13 101 14 [1,2,0,6,7,0,8,12,11,10,5,4] [] Required := by
  refine splitGap ?_ step405110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405111⟩, True.intro⟩, True.intro⟩, step405112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258904 : Forces 13 101 13 [1,2,0,6,7,0,8,12,11,10,5,4] [] Required := by
  refine advance 3 5 ?_ step351567
  decide +kernel

theorem step171228 : Forces 13 101 12 [1,2,0,6,7,0,8,0,11,10,5,4] [] Required := by
  refine splitGap ?_ step258901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258902⟩, True.intro⟩, True.intro⟩, step258903⟩, True.intro⟩, step258904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106088 : Forces 13 101 11 [1,2,0,6,7,0,8,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step171224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171225⟩, True.intro⟩, True.intro⟩, step171226⟩, True.intro⟩, step171227⟩, step171228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54931 : Forces 13 101 10 [1,2,0,6,7,0,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step106083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106084⟩, True.intro⟩, True.intro⟩, step106085⟩, True.intro⟩, step106086⟩, step106087⟩, step106088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24464 : Forces 13 101 9 [1,2,0,6,7,0,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54931
  decide +kernel

theorem step106089 : Forces 13 101 11 [1,2,0,6,7,0,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step106090 : Forces 13 101 11 [1,2,10,6,7,0,0,8,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step171229 : Forces 13 101 12 [1,2,0,6,7,10,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171230 : Forces 13 101 12 [1,2,11,6,7,10,0,8,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step258905 : Forces 13 101 13 [1,2,0,6,7,10,11,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step258906 : Forces 13 101 13 [1,2,12,6,7,10,11,8,0,0,5,4] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step258907 : Forces 13 101 13 [1,2,0,6,7,10,11,8,12,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step258908 : Forces 13 101 13 [1,2,0,6,7,10,11,8,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171231 : Forces 13 101 12 [1,2,0,6,7,10,11,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step258905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258907⟩, step258908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258909 : Forces 13 101 13 [1,2,0,6,7,10,0,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258910 : Forces 13 101 13 [1,2,12,6,7,10,0,8,11,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step258911 : Forces 13 101 13 [1,2,0,6,7,10,12,8,11,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step258912 : Forces 13 101 13 [1,2,0,6,7,10,0,8,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171232 : Forces 13 101 12 [1,2,0,6,7,10,0,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step258909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258911⟩, True.intro⟩, True.intro⟩, step258912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258913 : Forces 13 101 13 [1,2,0,6,7,10,0,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258914 : Forces 13 101 13 [1,2,12,6,7,10,0,8,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step258915 : Forces 13 101 13 [1,2,0,6,7,10,12,8,0,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step258916 : Forces 13 101 13 [1,2,0,6,7,10,0,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171233 : Forces 13 101 12 [1,2,0,6,7,10,0,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step258913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258915⟩, True.intro⟩, step258916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106091 : Forces 13 101 11 [1,2,0,6,7,10,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171231⟩, True.intro⟩, step171232⟩, step171233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171234 : Forces 13 101 12 [1,2,0,6,7,0,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171235 : Forces 13 101 12 [1,2,11,6,7,0,10,8,0,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step171236 : Forces 13 101 12 [1,2,0,6,7,11,10,8,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step258917 : Forces 13 101 13 [1,2,0,6,7,0,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step258918 : Forces 13 101 13 [1,2,12,6,7,0,10,8,11,0,5,4] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step258919 : Forces 13 101 13 [1,2,0,6,7,12,10,8,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step405113 : Forces 13 101 15 [1,2,0,6,7,0,10,8,11,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405114 : Forces 13 101 15 [1,2,14,6,7,0,10,8,11,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step405115 : Forces 13 101 15 [1,2,0,6,7,14,10,8,11,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step351568 : Forces 13 101 14 [1,2,0,6,7,0,10,8,11,12,5,4] [] Required := by
  refine splitGap ?_ step405113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405114⟩, True.intro⟩, True.intro⟩, step405115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258920 : Forces 13 101 13 [1,2,0,6,7,0,10,8,11,12,5,4] [] Required := by
  refine advance 3 5 ?_ step351568
  decide +kernel

theorem step171237 : Forces 13 101 12 [1,2,0,6,7,0,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step258917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258918⟩, True.intro⟩, True.intro⟩, step258919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258921 : Forces 13 101 13 [1,2,0,6,7,0,10,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step258922 : Forces 13 101 13 [1,2,12,6,7,0,10,8,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step405116 : Forces 13 101 15 [1,2,0,6,7,12,10,8,0,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405117 : Forces 13 101 15 [1,2,14,6,7,12,10,8,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step405118 : Forces 13 101 15 [1,2,0,6,7,12,10,8,14,11,5,4] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step351569 : Forces 13 101 14 [1,2,0,6,7,12,10,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step405116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258923 : Forces 13 101 13 [1,2,0,6,7,12,10,8,0,11,5,4] [] Required := by
  refine advance 3 5 ?_ step351569
  decide +kernel

theorem step258924 : Forces 13 101 13 [1,2,0,6,7,0,10,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step171238 : Forces 13 101 12 [1,2,0,6,7,0,10,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step258921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258922⟩, True.intro⟩, True.intro⟩, step258923⟩, True.intro⟩, True.intro⟩, step258924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106092 : Forces 13 101 11 [1,2,0,6,7,0,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step171234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171235⟩, True.intro⟩, True.intro⟩, step171236⟩, True.intro⟩, True.intro⟩, step171237⟩, step171238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171239 : Forces 13 101 12 [1,2,0,6,7,0,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171240 : Forces 13 101 12 [1,2,11,6,7,0,0,8,10,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step171241 : Forces 13 101 12 [1,2,0,6,7,11,0,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step258925 : Forces 13 101 13 [1,2,0,6,7,0,11,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step258926 : Forces 13 101 13 [1,2,12,6,7,0,11,8,10,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step258927 : Forces 13 101 13 [1,2,0,6,7,12,11,8,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step258928 : Forces 13 101 13 [1,2,0,6,7,0,11,8,10,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step171242 : Forces 13 101 12 [1,2,0,6,7,0,11,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step258925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258926⟩, True.intro⟩, True.intro⟩, step258927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171243 : Forces 13 101 12 [1,2,0,6,7,0,0,8,10,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step106093 : Forces 13 101 11 [1,2,0,6,7,0,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step171239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171240⟩, True.intro⟩, True.intro⟩, step171241⟩, step171242⟩, True.intro⟩, True.intro⟩, step171243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171244 : Forces 13 101 12 [1,2,0,6,7,0,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step171245 : Forces 13 101 12 [1,2,11,6,7,0,0,8,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step258929 : Forces 13 101 13 [1,2,0,6,7,11,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258930 : Forces 13 101 13 [1,2,12,6,7,11,0,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step405119 : Forces 13 101 15 [1,2,0,6,7,11,12,8,0,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405120 : Forces 13 101 15 [1,2,14,6,7,11,12,8,0,10,5,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step405121 : Forces 13 101 15 [1,2,0,6,7,11,12,8,14,10,5,4] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step351570 : Forces 13 101 14 [1,2,0,6,7,11,12,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step405119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258931 : Forces 13 101 13 [1,2,0,6,7,11,12,8,0,10,5,4] [] Required := by
  refine advance 3 5 ?_ step351570
  decide +kernel

theorem step405122 : Forces 13 101 15 [1,2,0,6,7,11,0,8,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405123 : Forces 13 101 15 [1,2,14,6,7,11,0,8,12,10,5,4] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step405124 : Forces 13 101 15 [1,2,0,6,7,11,14,8,12,10,5,4] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step351571 : Forces 13 101 14 [1,2,0,6,7,11,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step405122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258932 : Forces 13 101 13 [1,2,0,6,7,11,0,8,12,10,5,4] [] Required := by
  refine advance 3 5 ?_ step351571
  decide +kernel

theorem step171246 : Forces 13 101 12 [1,2,0,6,7,11,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step258929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258931⟩, True.intro⟩, step258932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171247 : Forces 13 101 12 [1,2,0,6,7,0,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step171248 : Forces 13 101 12 [1,2,0,6,7,0,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step106094 : Forces 13 101 11 [1,2,0,6,7,0,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step171244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171245⟩, True.intro⟩, True.intro⟩, step171246⟩, step171247⟩, True.intro⟩, step171248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54932 : Forces 13 101 10 [1,2,0,6,7,0,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step106089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106090⟩, True.intro⟩, True.intro⟩, step106091⟩, step106092⟩, True.intro⟩, step106093⟩, step106094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24465 : Forces 13 101 9 [1,2,0,6,7,0,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54932
  decide +kernel

theorem step106095 : Forces 13 101 11 [1,2,0,6,7,0,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step106096 : Forces 13 101 11 [1,2,10,6,7,0,0,0,8,0,5,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step171249 : Forces 13 101 12 [1,2,0,6,7,10,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step171250 : Forces 13 101 12 [1,2,11,6,7,10,0,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step258933 : Forces 13 101 13 [1,2,0,6,7,10,11,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258934 : Forces 13 101 13 [1,2,12,6,7,10,11,0,8,0,5,4] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step258935 : Forces 13 101 13 [1,2,0,6,7,10,11,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step258936 : Forces 13 101 13 [1,2,0,6,7,10,11,0,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171251 : Forces 13 101 12 [1,2,0,6,7,10,11,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step258933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258935⟩, True.intro⟩, step258936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258937 : Forces 13 101 13 [1,2,0,6,7,10,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258938 : Forces 13 101 13 [1,2,12,6,7,10,0,11,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step258939 : Forces 13 101 13 [1,2,0,6,7,10,12,11,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step258940 : Forces 13 101 13 [1,2,0,6,7,10,0,11,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step171252 : Forces 13 101 12 [1,2,0,6,7,10,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step258937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258939⟩, True.intro⟩, True.intro⟩, step258940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171253 : Forces 13 101 12 [1,2,0,6,7,10,0,0,8,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x2e990730739439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step106097 : Forces 13 101 11 [1,2,0,6,7,10,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171251⟩, step171252⟩, True.intro⟩, step171253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171254 : Forces 13 101 12 [1,2,0,6,7,0,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171255 : Forces 13 101 12 [1,2,11,6,7,0,10,0,8,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step258941 : Forces 13 101 13 [1,2,0,6,7,11,10,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258942 : Forces 13 101 13 [1,2,12,6,7,11,10,0,8,0,5,4] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step405125 : Forces 13 101 15 [1,2,0,6,7,11,10,12,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405126 : Forces 13 101 15 [1,2,14,6,7,11,10,12,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step405127 : Forces 13 101 15 [1,2,0,6,7,11,10,12,8,14,5,4] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step351572 : Forces 13 101 14 [1,2,0,6,7,11,10,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step405125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258943 : Forces 13 101 13 [1,2,0,6,7,11,10,12,8,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351572
  decide +kernel

theorem step258944 : Forces 13 101 13 [1,2,0,6,7,11,10,0,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step171256 : Forces 13 101 12 [1,2,0,6,7,11,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step258941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258943⟩, True.intro⟩, step258944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258945 : Forces 13 101 13 [1,2,0,6,7,0,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step258946 : Forces 13 101 13 [1,2,12,6,7,0,10,11,8,0,5,4] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step258947 : Forces 13 101 13 [1,2,0,6,7,12,10,11,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step258948 : Forces 13 101 13 [1,2,0,6,7,0,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171257 : Forces 13 101 12 [1,2,0,6,7,0,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step258945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258946⟩, True.intro⟩, True.intro⟩, step258947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171258 : Forces 13 101 12 [1,2,0,6,7,0,10,0,8,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step106098 : Forces 13 101 11 [1,2,0,6,7,0,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step171254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171255⟩, True.intro⟩, True.intro⟩, step171256⟩, True.intro⟩, step171257⟩, True.intro⟩, step171258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171259 : Forces 13 101 12 [1,2,0,6,7,0,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step171260 : Forces 13 101 12 [1,2,11,6,7,0,0,10,8,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step171261 : Forces 13 101 12 [1,2,0,6,7,11,0,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step258949 : Forces 13 101 13 [1,2,0,6,7,0,11,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step258950 : Forces 13 101 13 [1,2,12,6,7,0,11,10,8,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step405128 : Forces 13 101 15 [1,2,0,6,7,12,11,10,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405129 : Forces 13 101 15 [1,2,14,6,7,12,11,10,8,0,5,4] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step405130 : Forces 13 101 15 [1,2,0,6,7,12,11,10,8,14,5,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step351573 : Forces 13 101 14 [1,2,0,6,7,12,11,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step405128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258951 : Forces 13 101 13 [1,2,0,6,7,12,11,10,8,0,5,4] [] Required := by
  refine advance 3 5 ?_ step351573
  decide +kernel

theorem step258952 : Forces 13 101 13 [1,2,0,6,7,0,11,10,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step171262 : Forces 13 101 12 [1,2,0,6,7,0,11,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step258949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258950⟩, True.intro⟩, True.intro⟩, step258951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171263 : Forces 13 101 12 [1,2,0,6,7,0,0,10,8,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x1344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step106099 : Forces 13 101 11 [1,2,0,6,7,0,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step171259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171260⟩, True.intro⟩, True.intro⟩, step171261⟩, step171262⟩, True.intro⟩, True.intro⟩, step171263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106100 : Forces 13 101 11 [1,2,0,6,7,0,0,0,8,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step54933 : Forces 13 101 10 [1,2,0,6,7,0,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step106095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106096⟩, True.intro⟩, True.intro⟩, step106097⟩, step106098⟩, step106099⟩, True.intro⟩, step106100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24466 : Forces 13 101 9 [1,2,0,6,7,0,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step54933
  decide +kernel

theorem step24467 : Forces 13 101 9 [1,2,0,6,7,0,0,0,0,8,5,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step11039 : Forces 13 101 8 [1,2,0,6,7,0,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step24461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24462⟩, True.intro⟩, True.intro⟩, step24463⟩, step24464⟩, step24465⟩, step24466⟩, step24467⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

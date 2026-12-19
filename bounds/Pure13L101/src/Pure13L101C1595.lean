import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42412 : Forces 13 101 9 [1,0,0,0,4,0,6,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step149868 : Forces 13 101 11 [1,8,0,0,4,0,6,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step228646 : Forces 13 101 12 [1,8,10,0,4,0,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step322229 : Forces 13 101 13 [1,8,10,11,4,0,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322230 : Forces 13 101 13 [1,8,10,11,4,12,6,7,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step322231 : Forces 13 101 13 [1,8,10,11,4,0,6,7,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step322232 : Forces 13 101 13 [1,8,10,11,4,0,6,7,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228647 : Forces 13 101 12 [1,8,10,11,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step322229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322230⟩, True.intro⟩, True.intro⟩, step322231⟩, step322232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322233 : Forces 13 101 13 [1,8,10,0,4,11,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step322234 : Forces 13 101 13 [1,8,10,12,4,11,6,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step322235 : Forces 13 101 13 [1,8,10,0,4,11,6,7,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step322236 : Forces 13 101 13 [1,8,10,0,4,11,6,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228648 : Forces 13 101 12 [1,8,10,0,4,11,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step322233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322235⟩, step322236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228649 : Forces 13 101 12 [1,8,10,0,4,0,6,7,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step322237 : Forces 13 101 13 [1,8,10,0,4,0,6,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step322238 : Forces 13 101 13 [1,8,10,12,4,0,6,7,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step322239 : Forces 13 101 13 [1,8,10,0,4,12,6,7,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step322240 : Forces 13 101 13 [1,8,10,0,4,0,6,7,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step228650 : Forces 13 101 12 [1,8,10,0,4,0,6,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step322237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322238⟩, True.intro⟩, step322239⟩, True.intro⟩, True.intro⟩, step322240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149869 : Forces 13 101 11 [1,8,10,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step228646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228647⟩, True.intro⟩, step228648⟩, True.intro⟩, True.intro⟩, step228649⟩, step228650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228651 : Forces 13 101 12 [1,8,0,10,4,0,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step322241 : Forces 13 101 13 [1,8,11,10,4,0,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322242 : Forces 13 101 13 [1,8,11,10,4,12,6,7,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step322243 : Forces 13 101 13 [1,8,11,10,4,0,6,7,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step448580 : Forces 13 101 17 [1,8,11,10,4,0,6,7,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448581 : Forces 13 101 17 [1,8,11,10,4,16,6,7,0,12,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step448582 : Forces 13 101 17 [1,8,11,10,4,0,6,7,16,12,3,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step442070 : Forces 13 101 16 [1,8,11,10,4,0,6,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step448580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448581⟩, True.intro⟩, True.intro⟩, step448582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425852 : Forces 13 101 15 [1,8,11,10,4,0,6,7,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442070
  decide +kernel

theorem step389884 : Forces 13 101 14 [1,8,11,10,4,0,6,7,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step425852
  decide +kernel

theorem step322244 : Forces 13 101 13 [1,8,11,10,4,0,6,7,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step389884
  decide +kernel

theorem step228652 : Forces 13 101 12 [1,8,11,10,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step322241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322242⟩, True.intro⟩, True.intro⟩, step322243⟩, step322244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322245 : Forces 13 101 13 [1,8,0,10,4,11,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322246 : Forces 13 101 13 [1,8,12,10,4,11,6,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step322247 : Forces 13 101 13 [1,8,0,10,4,11,6,7,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322248 : Forces 13 101 13 [1,8,0,10,4,11,6,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228653 : Forces 13 101 12 [1,8,0,10,4,11,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step322245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322247⟩, step322248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322249 : Forces 13 101 13 [1,8,0,10,4,0,6,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step442071 : Forces 13 101 16 [1,8,12,10,4,0,6,7,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442072 : Forces 13 101 16 [1,8,12,10,4,15,6,7,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step442073 : Forces 13 101 16 [1,8,12,10,4,0,6,7,11,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step425853 : Forces 13 101 15 [1,8,12,10,4,0,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step442071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389885 : Forces 13 101 14 [1,8,12,10,4,0,6,7,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step425853
  decide +kernel

theorem step322250 : Forces 13 101 13 [1,8,12,10,4,0,6,7,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step389885
  decide +kernel

theorem step322251 : Forces 13 101 13 [1,8,0,10,4,12,6,7,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step322252 : Forces 13 101 13 [1,8,0,10,4,0,6,7,11,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] ?_
  decide +kernel

theorem step228654 : Forces 13 101 12 [1,8,0,10,4,0,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step322249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322250⟩, True.intro⟩, True.intro⟩, step322251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228655 : Forces 13 101 12 [1,8,0,10,4,0,6,7,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149870 : Forces 13 101 11 [1,8,0,10,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step228651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228652⟩, True.intro⟩, True.intro⟩, step228653⟩, True.intro⟩, True.intro⟩, step228654⟩, step228655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228656 : Forces 13 101 12 [1,8,0,0,4,10,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step228657 : Forces 13 101 12 [1,8,11,0,4,10,6,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step322253 : Forces 13 101 13 [1,8,0,11,4,10,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322254 : Forces 13 101 13 [1,8,12,11,4,10,6,7,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step322255 : Forces 13 101 13 [1,8,0,11,4,10,6,7,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322256 : Forces 13 101 13 [1,8,0,11,4,10,6,7,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228658 : Forces 13 101 12 [1,8,0,11,4,10,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step322253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322255⟩, step322256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322257 : Forces 13 101 13 [1,8,0,0,4,10,6,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322258 : Forces 13 101 13 [1,8,12,0,4,10,6,7,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step322259 : Forces 13 101 13 [1,8,0,12,4,10,6,7,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step322260 : Forces 13 101 13 [1,8,0,0,4,10,6,7,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step228659 : Forces 13 101 12 [1,8,0,0,4,10,6,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step322257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322258⟩, step322259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228660 : Forces 13 101 12 [1,8,0,0,4,10,6,7,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149871 : Forces 13 101 11 [1,8,0,0,4,10,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step228656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228657⟩, step228658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228659⟩, step228660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228661 : Forces 13 101 12 [1,8,0,0,4,0,6,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step322261 : Forces 13 101 13 [1,8,11,0,4,0,6,7,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322262 : Forces 13 101 13 [1,8,11,12,4,0,6,7,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step425854 : Forces 13 101 15 [1,8,11,0,4,12,6,7,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425855 : Forces 13 101 15 [1,8,11,14,4,12,6,7,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step425856 : Forces 13 101 15 [1,8,11,0,4,12,6,7,10,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step389886 : Forces 13 101 14 [1,8,11,0,4,12,6,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step425854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322263 : Forces 13 101 13 [1,8,11,0,4,12,6,7,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step389886
  decide +kernel

theorem step322264 : Forces 13 101 13 [1,8,11,0,4,0,6,7,10,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228662 : Forces 13 101 12 [1,8,11,0,4,0,6,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step322261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322262⟩, True.intro⟩, step322263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322265 : Forces 13 101 13 [1,8,0,11,4,0,6,7,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322266 : Forces 13 101 13 [1,8,12,11,4,0,6,7,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step322267 : Forces 13 101 13 [1,8,0,11,4,12,6,7,10,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322268 : Forces 13 101 13 [1,8,0,11,4,0,6,7,10,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228663 : Forces 13 101 12 [1,8,0,11,4,0,6,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step322265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322266⟩, True.intro⟩, True.intro⟩, step322267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228664 : Forces 13 101 12 [1,8,0,0,4,11,6,7,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step228665 : Forces 13 101 12 [1,8,0,0,4,0,6,7,10,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step149872 : Forces 13 101 11 [1,8,0,0,4,0,6,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step228661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228662⟩, step228663⟩, True.intro⟩, step228664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149873 : Forces 13 101 11 [1,8,0,0,4,0,6,7,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step87793 : Forces 13 101 10 [1,8,0,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step149868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149869⟩, step149870⟩, True.intro⟩, step149871⟩, True.intro⟩, True.intro⟩, step149872⟩, step149873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42413 : Forces 13 101 9 [1,8,0,0,4,0,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87793
  decide +kernel

theorem step87794 : Forces 13 101 10 [1,0,8,0,4,0,6,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step228666 : Forces 13 101 12 [1,9,8,0,4,0,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step322269 : Forces 13 101 13 [1,9,8,11,4,0,6,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322270 : Forces 13 101 13 [1,9,8,11,4,12,6,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step322271 : Forces 13 101 13 [1,9,8,11,4,0,6,7,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step322272 : Forces 13 101 13 [1,9,8,11,4,0,6,7,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228667 : Forces 13 101 12 [1,9,8,11,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step322269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322270⟩, True.intro⟩, True.intro⟩, step322271⟩, step322272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228668 : Forces 13 101 12 [1,9,8,0,4,11,6,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step228669 : Forces 13 101 12 [1,9,8,0,4,0,6,7,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step322273 : Forces 13 101 13 [1,9,8,0,4,0,6,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step322274 : Forces 13 101 13 [1,9,8,12,4,0,6,7,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step322275 : Forces 13 101 13 [1,9,8,0,4,12,6,7,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step322276 : Forces 13 101 13 [1,9,8,0,4,0,6,7,12,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c931468a41852082902)] ?_
  decide +kernel

theorem step228670 : Forces 13 101 12 [1,9,8,0,4,0,6,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step322273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322274⟩, True.intro⟩, step322275⟩, True.intro⟩, True.intro⟩, step322276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149874 : Forces 13 101 11 [1,9,8,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step228666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228667⟩, True.intro⟩, step228668⟩, True.intro⟩, True.intro⟩, step228669⟩, step228670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87795 : Forces 13 101 10 [1,9,8,0,4,0,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149874
  decide +kernel

theorem step87796 : Forces 13 101 10 [1,0,8,9,4,0,6,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step87797 : Forces 13 101 10 [1,0,8,0,4,9,6,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step87798 : Forces 13 101 10 [1,0,8,0,4,0,6,7,9,0,3,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step149875 : Forces 13 101 11 [1,0,8,0,4,0,6,7,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step442074 : Forces 13 101 16 [1,10,8,0,4,0,6,7,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step442075 : Forces 13 101 16 [1,10,8,15,4,0,6,7,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step442076 : Forces 13 101 16 [1,10,8,0,4,15,6,7,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step448583 : Forces 13 101 17 [1,10,8,0,4,0,6,7,15,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448584 : Forces 13 101 17 [1,10,8,16,4,0,6,7,15,9,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step448585 : Forces 13 101 17 [1,10,8,0,4,16,6,7,15,9,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step442077 : Forces 13 101 16 [1,10,8,0,4,0,6,7,15,9,3,2] [] Required := by
  refine splitGap ?_ step448583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448584⟩, True.intro⟩, step448585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425857 : Forces 13 101 15 [1,10,8,0,4,0,6,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step442074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442075⟩, True.intro⟩, step442076⟩, True.intro⟩, True.intro⟩, step442077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389887 : Forces 13 101 14 [1,10,8,0,4,0,6,7,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425857
  decide +kernel

theorem step322277 : Forces 13 101 13 [1,10,8,0,4,0,6,7,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step389887
  decide +kernel

theorem step228671 : Forces 13 101 12 [1,10,8,0,4,0,6,7,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step322277
  decide +kernel

theorem step149876 : Forces 13 101 11 [1,10,8,0,4,0,6,7,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step228671
  decide +kernel

theorem step149877 : Forces 13 101 11 [1,0,8,10,4,0,6,7,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149878 : Forces 13 101 11 [1,0,8,0,4,10,6,7,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step149879 : Forces 13 101 11 [1,0,8,0,4,0,6,7,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87799 : Forces 13 101 10 [1,0,8,0,4,0,6,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step149875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149876⟩, True.intro⟩, step149877⟩, True.intro⟩, step149878⟩, True.intro⟩, True.intro⟩, step149879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42414 : Forces 13 101 9 [1,0,8,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87795⟩, True.intro⟩, step87796⟩, True.intro⟩, step87797⟩, True.intro⟩, True.intro⟩, step87798⟩, step87799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87800 : Forces 13 101 10 [1,0,0,8,4,0,6,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step228672 : Forces 13 101 12 [1,9,0,8,4,0,6,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step425858 : Forces 13 101 15 [1,9,11,8,4,0,6,7,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step425859 : Forces 13 101 15 [1,9,11,8,4,14,6,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step425860 : Forces 13 101 15 [1,9,11,8,4,0,6,7,14,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step425861 : Forces 13 101 15 [1,9,11,8,4,0,6,7,0,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step389888 : Forces 13 101 14 [1,9,11,8,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step425858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425859⟩, True.intro⟩, True.intro⟩, step425860⟩, step425861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322278 : Forces 13 101 13 [1,9,11,8,4,0,6,7,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step389888
  decide +kernel

theorem step228673 : Forces 13 101 12 [1,9,11,8,4,0,6,7,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step322278
  decide +kernel

theorem step228674 : Forces 13 101 12 [1,9,0,8,4,11,6,7,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c3c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step228675 : Forces 13 101 12 [1,9,0,8,4,0,6,7,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step228676 : Forces 13 101 12 [1,9,0,8,4,0,6,7,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step149880 : Forces 13 101 11 [1,9,0,8,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step228672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228673⟩, True.intro⟩, True.intro⟩, step228674⟩, True.intro⟩, True.intro⟩, step228675⟩, step228676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87801 : Forces 13 101 10 [1,9,0,8,4,0,6,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149880
  decide +kernel

theorem step87802 : Forces 13 101 10 [1,0,9,8,4,0,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0524e448314398818c3162882),(416,p 0x1964b4a04a4e448314398818c3162882),(417,p 0xcb24a50252722398a18c4162882)] ?_
  decide +kernel

theorem step87803 : Forces 13 101 10 [1,0,0,8,4,9,6,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step87804 : Forces 13 101 10 [1,0,0,8,4,0,6,7,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87805 : Forces 13 101 10 [1,0,0,8,4,0,6,7,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42415 : Forces 13 101 9 [1,0,0,8,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87801⟩, step87802⟩, True.intro⟩, True.intro⟩, step87803⟩, True.intro⟩, True.intro⟩, step87804⟩, step87805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42416 : Forces 13 101 9 [1,0,0,0,4,8,6,7,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42417 : Forces 13 101 9 [1,0,0,0,4,0,6,7,8,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a39324c51e6962882)] ?_
  decide +kernel

theorem step42418 : Forces 13 101 9 [1,0,0,0,4,0,6,7,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step19160 : Forces 13 101 8 [1,0,0,0,4,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42413⟩, step42414⟩, step42415⟩, True.intro⟩, step42416⟩, True.intro⟩, True.intro⟩, step42417⟩, step42418⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

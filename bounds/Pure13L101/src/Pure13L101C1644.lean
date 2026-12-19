import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step151179 : Forces 13 101 11 [1,6,0,0,8,0,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step230975 : Forces 13 101 12 [1,6,10,0,8,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step325322 : Forces 13 101 13 [1,6,10,11,8,0,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step325323 : Forces 13 101 13 [1,6,10,11,8,12,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step325324 : Forces 13 101 13 [1,6,10,11,8,0,4,9,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step325325 : Forces 13 101 13 [1,6,10,11,8,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230976 : Forces 13 101 12 [1,6,10,11,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325323⟩, True.intro⟩, True.intro⟩, step325324⟩, step325325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325326 : Forces 13 101 13 [1,6,10,0,8,11,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step426913 : Forces 13 101 15 [1,6,10,12,8,11,4,9,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step426914 : Forces 13 101 15 [1,6,10,12,8,11,4,9,14,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step426915 : Forces 13 101 15 [1,6,10,12,8,11,4,9,0,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step391774 : Forces 13 101 14 [1,6,10,12,8,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step426913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426914⟩, step426915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325327 : Forces 13 101 13 [1,6,10,12,8,11,4,9,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391774
  decide +kernel

theorem step426916 : Forces 13 101 15 [1,6,10,0,8,11,4,9,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426917 : Forces 13 101 15 [1,6,10,14,8,11,4,9,12,0,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step426918 : Forces 13 101 15 [1,6,10,0,8,11,4,9,12,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step391775 : Forces 13 101 14 [1,6,10,0,8,11,4,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step426916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325328 : Forces 13 101 13 [1,6,10,0,8,11,4,9,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391775
  decide +kernel

theorem step325329 : Forces 13 101 13 [1,6,10,0,8,11,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230977 : Forces 13 101 12 [1,6,10,0,8,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325328⟩, step325329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325330 : Forces 13 101 13 [1,6,10,0,8,0,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step325331 : Forces 13 101 13 [1,6,10,12,8,0,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325332 : Forces 13 101 13 [1,6,10,0,8,12,4,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step325333 : Forces 13 101 13 [1,6,10,0,8,0,4,9,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230978 : Forces 13 101 12 [1,6,10,0,8,0,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step325330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325331⟩, True.intro⟩, step325332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230979 : Forces 13 101 12 [1,6,10,0,8,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151180 : Forces 13 101 11 [1,6,10,0,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230976⟩, True.intro⟩, step230977⟩, True.intro⟩, True.intro⟩, step230978⟩, step230979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230980 : Forces 13 101 12 [1,6,0,10,8,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step230981 : Forces 13 101 12 [1,6,11,10,8,0,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step325334 : Forces 13 101 13 [1,6,0,10,8,11,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325335 : Forces 13 101 13 [1,6,12,10,8,11,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step426919 : Forces 13 101 15 [1,6,0,10,8,11,4,9,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426920 : Forces 13 101 15 [1,6,14,10,8,11,4,9,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step426921 : Forces 13 101 15 [1,6,0,10,8,11,4,9,12,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step391776 : Forces 13 101 14 [1,6,0,10,8,11,4,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step426919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325336 : Forces 13 101 13 [1,6,0,10,8,11,4,9,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391776
  decide +kernel

theorem step325337 : Forces 13 101 13 [1,6,0,10,8,11,4,9,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step230982 : Forces 13 101 12 [1,6,0,10,8,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325336⟩, step325337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325338 : Forces 13 101 13 [1,6,0,10,8,0,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325339 : Forces 13 101 13 [1,6,12,10,8,0,4,9,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325340 : Forces 13 101 13 [1,6,0,10,8,12,4,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step325341 : Forces 13 101 13 [1,6,0,10,8,0,4,9,11,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step230983 : Forces 13 101 12 [1,6,0,10,8,0,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step325338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325339⟩, True.intro⟩, True.intro⟩, step325340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325342 : Forces 13 101 13 [1,6,0,10,8,0,4,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step325343 : Forces 13 101 13 [1,6,12,10,8,0,4,9,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325344 : Forces 13 101 13 [1,6,0,10,8,12,4,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step325345 : Forces 13 101 13 [1,6,0,10,8,0,4,9,12,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step230984 : Forces 13 101 12 [1,6,0,10,8,0,4,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step325342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325343⟩, True.intro⟩, True.intro⟩, step325344⟩, True.intro⟩, True.intro⟩, step325345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151181 : Forces 13 101 11 [1,6,0,10,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230981⟩, True.intro⟩, True.intro⟩, step230982⟩, True.intro⟩, True.intro⟩, step230983⟩, step230984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230985 : Forces 13 101 12 [1,6,0,0,8,10,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step230986 : Forces 13 101 12 [1,6,11,0,8,10,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step325346 : Forces 13 101 13 [1,6,0,11,8,10,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325347 : Forces 13 101 13 [1,6,12,11,8,10,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step442465 : Forces 13 101 16 [1,6,0,11,8,10,4,9,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442466 : Forces 13 101 16 [1,6,15,11,8,10,4,9,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step442467 : Forces 13 101 16 [1,6,0,11,8,10,4,9,12,15,3,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step426922 : Forces 13 101 15 [1,6,0,11,8,10,4,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step442465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391777 : Forces 13 101 14 [1,6,0,11,8,10,4,9,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426922
  decide +kernel

theorem step325348 : Forces 13 101 13 [1,6,0,11,8,10,4,9,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391777
  decide +kernel

theorem step325349 : Forces 13 101 13 [1,6,0,11,8,10,4,9,0,12,3,2] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step230987 : Forces 13 101 12 [1,6,0,11,8,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step325346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325348⟩, step325349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325350 : Forces 13 101 13 [1,6,0,0,8,10,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step325351 : Forces 13 101 13 [1,6,12,0,8,10,4,9,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step325352 : Forces 13 101 13 [1,6,0,12,8,10,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325353 : Forces 13 101 13 [1,6,0,0,8,10,4,9,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step230988 : Forces 13 101 12 [1,6,0,0,8,10,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step325350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325351⟩, step325352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230989 : Forces 13 101 12 [1,6,0,0,8,10,4,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151182 : Forces 13 101 11 [1,6,0,0,8,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step230985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230986⟩, step230987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230988⟩, step230989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230990 : Forces 13 101 12 [1,6,0,0,8,0,4,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step325354 : Forces 13 101 13 [1,6,11,0,8,0,4,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step325355 : Forces 13 101 13 [1,6,11,12,8,0,4,9,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step426923 : Forces 13 101 15 [1,6,11,0,8,12,4,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426924 : Forces 13 101 15 [1,6,11,14,8,12,4,9,10,0,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step426925 : Forces 13 101 15 [1,6,11,0,8,12,4,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391778 : Forces 13 101 14 [1,6,11,0,8,12,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step426923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325356 : Forces 13 101 13 [1,6,11,0,8,12,4,9,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step391778
  decide +kernel

theorem step325357 : Forces 13 101 13 [1,6,11,0,8,0,4,9,10,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230991 : Forces 13 101 12 [1,6,11,0,8,0,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step325354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325355⟩, True.intro⟩, step325356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230992 : Forces 13 101 12 [1,6,0,11,8,0,4,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step230993 : Forces 13 101 12 [1,6,0,0,8,11,4,9,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step230994 : Forces 13 101 12 [1,6,0,0,8,0,4,9,10,11,3,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step151183 : Forces 13 101 11 [1,6,0,0,8,0,4,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step230990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step230991⟩, step230992⟩, True.intro⟩, step230993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151184 : Forces 13 101 11 [1,6,0,0,8,0,4,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88734 : Forces 13 101 10 [1,6,0,0,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151180⟩, step151181⟩, True.intro⟩, step151182⟩, True.intro⟩, True.intro⟩, step151183⟩, step151184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151185 : Forces 13 101 11 [1,6,0,0,8,0,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step230995 : Forces 13 101 12 [1,6,10,0,8,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step325358 : Forces 13 101 13 [1,6,10,11,8,0,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step325359 : Forces 13 101 13 [1,6,10,11,8,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step325360 : Forces 13 101 13 [1,6,10,11,8,0,4,12,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step325361 : Forces 13 101 13 [1,6,10,11,8,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230996 : Forces 13 101 12 [1,6,10,11,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325359⟩, True.intro⟩, step325360⟩, True.intro⟩, step325361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325362 : Forces 13 101 13 [1,6,10,0,8,11,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391779 : Forces 13 101 14 [1,6,10,12,8,11,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step391780 : Forces 13 101 14 [1,6,10,12,8,11,4,13,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step391781 : Forces 13 101 14 [1,6,10,12,8,11,4,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step325363 : Forces 13 101 13 [1,6,10,12,8,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step391779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391780⟩, True.intro⟩, step391781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325364 : Forces 13 101 13 [1,6,10,0,8,11,4,12,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step325365 : Forces 13 101 13 [1,6,10,0,8,11,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230997 : Forces 13 101 12 [1,6,10,0,8,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325364⟩, True.intro⟩, step325365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325366 : Forces 13 101 13 [1,6,10,0,8,0,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step325367 : Forces 13 101 13 [1,6,10,12,8,0,4,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325368 : Forces 13 101 13 [1,6,10,0,8,12,4,11,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step325369 : Forces 13 101 13 [1,6,10,0,8,0,4,11,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230998 : Forces 13 101 12 [1,6,10,0,8,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step325366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325367⟩, True.intro⟩, step325368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230999 : Forces 13 101 12 [1,6,10,0,8,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151186 : Forces 13 101 11 [1,6,10,0,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230996⟩, True.intro⟩, step230997⟩, True.intro⟩, step230998⟩, True.intro⟩, step230999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231000 : Forces 13 101 12 [1,6,0,10,8,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step231001 : Forces 13 101 12 [1,6,11,10,8,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step325370 : Forces 13 101 13 [1,6,0,10,8,11,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325371 : Forces 13 101 13 [1,6,12,10,8,11,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step391782 : Forces 13 101 14 [1,6,0,10,8,11,4,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391783 : Forces 13 101 14 [1,6,13,10,8,11,4,12,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391784 : Forces 13 101 14 [1,6,0,10,8,11,4,12,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325372 : Forces 13 101 13 [1,6,0,10,8,11,4,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step391782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325373 : Forces 13 101 13 [1,6,0,10,8,11,4,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231002 : Forces 13 101 12 [1,6,0,10,8,11,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325372⟩, True.intro⟩, step325373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325374 : Forces 13 101 13 [1,6,0,10,8,0,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325375 : Forces 13 101 13 [1,6,12,10,8,0,4,11,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325376 : Forces 13 101 13 [1,6,0,10,8,12,4,11,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step325377 : Forces 13 101 13 [1,6,0,10,8,0,4,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231003 : Forces 13 101 12 [1,6,0,10,8,0,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step325374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325375⟩, True.intro⟩, True.intro⟩, step325376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325378 : Forces 13 101 13 [1,6,0,10,8,0,4,0,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325379 : Forces 13 101 13 [1,6,12,10,8,0,4,0,9,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step325380 : Forces 13 101 13 [1,6,0,10,8,12,4,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step325381 : Forces 13 101 13 [1,6,0,10,8,0,4,12,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231004 : Forces 13 101 12 [1,6,0,10,8,0,4,0,9,11,3,2] [] Required := by
  refine splitGap ?_ step325378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325379⟩, True.intro⟩, True.intro⟩, step325380⟩, True.intro⟩, step325381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151187 : Forces 13 101 11 [1,6,0,10,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231001⟩, True.intro⟩, True.intro⟩, step231002⟩, True.intro⟩, step231003⟩, True.intro⟩, step231004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231005 : Forces 13 101 12 [1,6,0,0,8,10,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step231006 : Forces 13 101 12 [1,6,11,0,8,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step325382 : Forces 13 101 13 [1,6,0,11,8,10,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325383 : Forces 13 101 13 [1,6,12,11,8,10,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step391785 : Forces 13 101 14 [1,6,0,11,8,10,4,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step391786 : Forces 13 101 14 [1,6,13,11,8,10,4,12,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step391787 : Forces 13 101 14 [1,6,0,11,8,10,4,12,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step325384 : Forces 13 101 13 [1,6,0,11,8,10,4,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step391785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391788 : Forces 13 101 14 [1,6,0,11,8,10,4,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step391789 : Forces 13 101 14 [1,6,13,11,8,10,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step391790 : Forces 13 101 14 [1,6,0,11,8,10,4,13,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step325385 : Forces 13 101 13 [1,6,0,11,8,10,4,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step391788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231007 : Forces 13 101 12 [1,6,0,11,8,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step325382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325384⟩, True.intro⟩, step325385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325386 : Forces 13 101 13 [1,6,0,0,8,10,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step325387 : Forces 13 101 13 [1,6,12,0,8,10,4,11,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step325388 : Forces 13 101 13 [1,6,0,12,8,10,4,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step325389 : Forces 13 101 13 [1,6,0,0,8,10,4,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231008 : Forces 13 101 12 [1,6,0,0,8,10,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step325386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325387⟩, step325388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231009 : Forces 13 101 12 [1,6,0,0,8,10,4,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151188 : Forces 13 101 11 [1,6,0,0,8,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231006⟩, step231007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231008⟩, True.intro⟩, step231009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231010 : Forces 13 101 12 [1,6,0,0,8,0,4,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step325390 : Forces 13 101 13 [1,6,11,0,8,0,4,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step325391 : Forces 13 101 13 [1,6,11,12,8,0,4,10,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step391791 : Forces 13 101 14 [1,6,11,0,8,12,4,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step391792 : Forces 13 101 14 [1,6,11,13,8,12,4,10,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step391793 : Forces 13 101 14 [1,6,11,0,8,12,4,10,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325392 : Forces 13 101 13 [1,6,11,0,8,12,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step391791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325393 : Forces 13 101 13 [1,6,11,0,8,0,4,10,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231011 : Forces 13 101 12 [1,6,11,0,8,0,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step325390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step325391⟩, True.intro⟩, step325392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231012 : Forces 13 101 12 [1,6,0,11,8,0,4,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step231013 : Forces 13 101 12 [1,6,0,0,8,11,4,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step231014 : Forces 13 101 12 [1,6,0,0,8,0,4,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151189 : Forces 13 101 11 [1,6,0,0,8,0,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step231010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231011⟩, step231012⟩, True.intro⟩, step231013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231015 : Forces 13 101 12 [1,6,0,0,8,0,4,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step231016 : Forces 13 101 12 [1,6,11,0,8,0,4,0,9,10,3,2] [] Required := by
  refine priced 10002 [(417,p 0x264a0e3c731458a41842082102),(833,p 0x992838f1cc5162106),(833,p 0x990838f1cc5162106),(834,p 0x26420e1cc6162106)] ?_
  decide +kernel

theorem step231017 : Forces 13 101 12 [1,6,0,11,8,0,4,0,9,10,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step231018 : Forces 13 101 12 [1,6,0,0,8,11,4,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step231019 : Forces 13 101 12 [1,6,0,0,8,0,4,11,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step151190 : Forces 13 101 11 [1,6,0,0,8,0,4,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step231015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231016⟩, step231017⟩, True.intro⟩, step231018⟩, True.intro⟩, step231019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88735 : Forces 13 101 10 [1,6,0,0,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step151185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151186⟩, step151187⟩, True.intro⟩, step151188⟩, True.intro⟩, step151189⟩, True.intro⟩, step151190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151191 : Forces 13 101 11 [1,6,0,0,8,0,4,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step231020 : Forces 13 101 12 [1,6,10,0,8,0,4,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step231021 : Forces 13 101 12 [1,6,10,11,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x65325071e398a),(2,p 0x1344841c398c)] ?_
  decide +kernel

theorem step231022 : Forces 13 101 12 [1,6,10,0,8,11,4,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x1944841c2908),(1,p 0x1544841c2908),(2,p 0x1344841c2908)] ?_
  decide +kernel

theorem step231023 : Forces 13 101 12 [1,6,10,0,8,0,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step231024 : Forces 13 101 12 [1,6,10,0,8,0,4,0,11,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0x264a0e3c731458a41842082102),(833,p 0x992838f1cc5162106),(833,p 0x990838f1cc5162106),(834,p 0x26420e1cc6162106)] ?_
  decide +kernel

theorem step151192 : Forces 13 101 11 [1,6,10,0,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step231020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231021⟩, True.intro⟩, step231022⟩, True.intro⟩, step231023⟩, step231024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231025 : Forces 13 101 12 [1,6,0,10,8,0,4,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step231026 : Forces 13 101 12 [1,6,11,10,8,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step391794 : Forces 13 101 14 [1,6,0,10,8,11,4,0,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step391795 : Forces 13 101 14 [1,6,13,10,8,11,4,0,0,9,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391796 : Forces 13 101 14 [1,6,0,10,8,11,4,13,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step448687 : Forces 13 101 17 [1,6,0,10,8,11,4,0,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step448688 : Forces 13 101 17 [1,6,16,10,8,11,4,0,13,9,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step448689 : Forces 13 101 17 [1,6,0,10,8,11,4,16,13,9,3,2] [] Required := by
  refine collision 3 6 7 9 29 ?_
  decide +kernel

theorem step442468 : Forces 13 101 16 [1,6,0,10,8,11,4,0,13,9,3,2] [] Required := by
  refine splitGap ?_ step448687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426926 : Forces 13 101 15 [1,6,0,10,8,11,4,0,13,9,3,2] [] Required := by
  refine advance 5 7 ?_ step442468
  decide +kernel

theorem step391797 : Forces 13 101 14 [1,6,0,10,8,11,4,0,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426926
  decide +kernel

theorem step325394 : Forces 13 101 13 [1,6,0,10,8,11,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step391794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391796⟩, step391797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231027 : Forces 13 101 12 [1,6,0,10,8,11,4,0,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325394
  decide +kernel

theorem step391798 : Forces 13 101 14 [1,6,0,10,8,0,4,11,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448690 : Forces 13 101 17 [1,6,13,10,8,0,4,11,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448691 : Forces 13 101 17 [1,6,13,10,8,16,4,11,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step448692 : Forces 13 101 17 [1,6,13,10,8,0,4,11,16,9,3,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step442469 : Forces 13 101 16 [1,6,13,10,8,0,4,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step448690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448691⟩, True.intro⟩, True.intro⟩, step448692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426927 : Forces 13 101 15 [1,6,13,10,8,0,4,11,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step442469
  decide +kernel

theorem step391799 : Forces 13 101 14 [1,6,13,10,8,0,4,11,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426927
  decide +kernel

theorem step391800 : Forces 13 101 14 [1,6,0,10,8,13,4,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step448693 : Forces 13 101 17 [1,6,0,10,8,0,4,11,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448694 : Forces 13 101 17 [1,6,16,10,8,0,4,11,13,9,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step448695 : Forces 13 101 17 [1,6,0,10,8,16,4,11,13,9,3,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step442470 : Forces 13 101 16 [1,6,0,10,8,0,4,11,13,9,3,2] [] Required := by
  refine splitGap ?_ step448693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448694⟩, True.intro⟩, True.intro⟩, step448695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426928 : Forces 13 101 15 [1,6,0,10,8,0,4,11,13,9,3,2] [] Required := by
  refine advance 6 8 ?_ step442470
  decide +kernel

theorem step391801 : Forces 13 101 14 [1,6,0,10,8,0,4,11,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426928
  decide +kernel

theorem step325395 : Forces 13 101 13 [1,6,0,10,8,0,4,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step391798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391799⟩, True.intro⟩, True.intro⟩, step391800⟩, True.intro⟩, True.intro⟩, step391801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231028 : Forces 13 101 12 [1,6,0,10,8,0,4,11,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325395
  decide +kernel

theorem step391802 : Forces 13 101 14 [1,6,0,10,8,0,4,0,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step391803 : Forces 13 101 14 [1,6,13,10,8,0,4,0,11,9,3,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step391804 : Forces 13 101 14 [1,6,0,10,8,13,4,0,11,9,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step442471 : Forces 13 101 16 [1,6,0,10,8,0,4,13,11,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442472 : Forces 13 101 16 [1,6,15,10,8,0,4,13,11,9,3,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step442473 : Forces 13 101 16 [1,6,0,10,8,15,4,13,11,9,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step426929 : Forces 13 101 15 [1,6,0,10,8,0,4,13,11,9,3,2] [] Required := by
  refine splitGap ?_ step442471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442472⟩, True.intro⟩, True.intro⟩, step442473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391805 : Forces 13 101 14 [1,6,0,10,8,0,4,13,11,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426929
  decide +kernel

theorem step325396 : Forces 13 101 13 [1,6,0,10,8,0,4,0,11,9,3,2] [] Required := by
  refine splitGap ?_ step391802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391803⟩, True.intro⟩, True.intro⟩, step391804⟩, True.intro⟩, step391805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231029 : Forces 13 101 12 [1,6,0,10,8,0,4,0,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325396
  decide +kernel

theorem step151193 : Forces 13 101 11 [1,6,0,10,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step231025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231026⟩, True.intro⟩, True.intro⟩, step231027⟩, True.intro⟩, step231028⟩, step231029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151194 : Forces 13 101 11 [1,6,0,0,8,10,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step151195 : Forces 13 101 11 [1,6,0,0,8,0,4,10,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step231030 : Forces 13 101 12 [1,6,0,0,8,0,4,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step231031 : Forces 13 101 12 [1,6,11,0,8,0,4,0,10,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0x264a0e3c731458a41842082102),(833,p 0x992838f1cc5162106),(833,p 0x990838f1cc5162106),(834,p 0x26420e1cc6162106)] ?_
  decide +kernel

theorem step231032 : Forces 13 101 12 [1,6,0,11,8,0,4,0,10,9,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step231033 : Forces 13 101 12 [1,6,0,0,8,11,4,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step231034 : Forces 13 101 12 [1,6,0,0,8,0,4,11,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step151196 : Forces 13 101 11 [1,6,0,0,8,0,4,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step231030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231031⟩, step231032⟩, True.intro⟩, step231033⟩, True.intro⟩, step231034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88736 : Forces 13 101 10 [1,6,0,0,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step151191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151192⟩, step151193⟩, True.intro⟩, step151194⟩, True.intro⟩, step151195⟩, step151196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88737 : Forces 13 101 10 [1,6,0,0,0,8,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step151197 : Forces 13 101 11 [1,6,9,0,0,8,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step231035 : Forces 13 101 12 [1,6,9,10,0,8,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step231036 : Forces 13 101 12 [1,6,9,10,11,8,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step231037 : Forces 13 101 12 [1,6,9,10,0,8,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step391806 : Forces 13 101 14 [1,6,9,10,0,8,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391807 : Forces 13 101 14 [1,6,9,10,13,8,4,0,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step391808 : Forces 13 101 14 [1,6,9,10,0,8,4,13,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step391809 : Forces 13 101 14 [1,6,9,10,0,8,4,0,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325397 : Forces 13 101 13 [1,6,9,10,0,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391807⟩, True.intro⟩, True.intro⟩, step391808⟩, True.intro⟩, step391809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231038 : Forces 13 101 12 [1,6,9,10,0,8,4,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325397
  decide +kernel

theorem step231039 : Forces 13 101 12 [1,6,9,10,0,8,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151198 : Forces 13 101 11 [1,6,9,10,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231036⟩, True.intro⟩, True.intro⟩, step231037⟩, step231038⟩, step231039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231040 : Forces 13 101 12 [1,6,9,0,10,8,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step231041 : Forces 13 101 12 [1,6,9,11,10,8,4,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xcb29928389418420a),(1,p 0x329a2420e),(1,p 0x4a52)] ?_
  decide +kernel

theorem step231042 : Forces 13 101 12 [1,6,9,0,10,8,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step391810 : Forces 13 101 14 [1,6,9,0,10,8,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391811 : Forces 13 101 14 [1,6,9,13,10,8,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step426930 : Forces 13 101 15 [1,6,9,0,10,8,4,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426931 : Forces 13 101 15 [1,6,9,14,10,8,4,13,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step426932 : Forces 13 101 15 [1,6,9,0,10,8,4,13,11,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step391812 : Forces 13 101 14 [1,6,9,0,10,8,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step426930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391813 : Forces 13 101 14 [1,6,9,0,10,8,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step325398 : Forces 13 101 13 [1,6,9,0,10,8,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step391810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391812⟩, True.intro⟩, step391813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231043 : Forces 13 101 12 [1,6,9,0,10,8,4,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325398
  decide +kernel

theorem step231044 : Forces 13 101 12 [1,6,9,0,10,8,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151199 : Forces 13 101 11 [1,6,9,0,10,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231042⟩, step231043⟩, step231044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151200 : Forces 13 101 11 [1,6,9,0,0,8,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x192529162108),(6667,p 0x2529162108)] ?_
  decide +kernel

theorem step231045 : Forces 13 101 12 [1,6,9,0,0,8,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step391814 : Forces 13 101 14 [1,6,9,11,0,8,4,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426933 : Forces 13 101 15 [1,6,9,11,13,8,4,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426934 : Forces 13 101 15 [1,6,9,11,13,8,4,14,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step426935 : Forces 13 101 15 [1,6,9,11,13,8,4,0,10,14,3,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step391815 : Forces 13 101 14 [1,6,9,11,13,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step426933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426934⟩, True.intro⟩, step426935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391816 : Forces 13 101 14 [1,6,9,11,0,8,4,13,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step391817 : Forces 13 101 14 [1,6,9,11,0,8,4,0,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325399 : Forces 13 101 13 [1,6,9,11,0,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step391814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391815⟩, True.intro⟩, True.intro⟩, step391816⟩, True.intro⟩, step391817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231046 : Forces 13 101 12 [1,6,9,11,0,8,4,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325399
  decide +kernel

theorem step391818 : Forces 13 101 14 [1,6,9,0,11,8,4,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426936 : Forces 13 101 15 [1,6,9,13,11,8,4,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426937 : Forces 13 101 15 [1,6,9,13,11,8,4,14,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step426938 : Forces 13 101 15 [1,6,9,13,11,8,4,0,10,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step391819 : Forces 13 101 14 [1,6,9,13,11,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step426936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426937⟩, True.intro⟩, step426938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391820 : Forces 13 101 14 [1,6,9,0,11,8,4,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step391821 : Forces 13 101 14 [1,6,9,0,11,8,4,0,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step325400 : Forces 13 101 13 [1,6,9,0,11,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step391818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391820⟩, True.intro⟩, step391821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231047 : Forces 13 101 12 [1,6,9,0,11,8,4,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step325400
  decide +kernel

theorem step231048 : Forces 13 101 12 [1,6,9,0,0,8,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step231049 : Forces 13 101 12 [1,6,9,0,0,8,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step151201 : Forces 13 101 11 [1,6,9,0,0,8,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231046⟩, step231047⟩, True.intro⟩, True.intro⟩, step231048⟩, True.intro⟩, step231049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151202 : Forces 13 101 11 [1,6,9,0,0,8,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88738 : Forces 13 101 10 [1,6,9,0,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151198⟩, step151199⟩, True.intro⟩, True.intro⟩, step151200⟩, step151201⟩, step151202⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

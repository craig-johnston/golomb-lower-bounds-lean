import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65342 : Forces 13 101 10 [1,6,0,8,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step120172 : Forces 13 101 11 [1,6,9,8,0,4,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step120173 : Forces 13 101 11 [1,6,9,8,10,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step191251 : Forces 13 101 12 [1,6,9,8,0,4,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step191252 : Forces 13 101 12 [1,6,9,8,11,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step191253 : Forces 13 101 12 [1,6,9,8,0,4,10,11,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step279224 : Forces 13 101 13 [1,6,9,8,0,4,10,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279225 : Forces 13 101 13 [1,6,9,8,12,4,10,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step279226 : Forces 13 101 13 [1,6,9,8,0,4,10,12,11,0,2,3] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step279227 : Forces 13 101 13 [1,6,9,8,0,4,10,0,11,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191254 : Forces 13 101 12 [1,6,9,8,0,4,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step279224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279225⟩, True.intro⟩, True.intro⟩, step279226⟩, True.intro⟩, step279227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191255 : Forces 13 101 12 [1,6,9,8,0,4,10,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120174 : Forces 13 101 11 [1,6,9,8,0,4,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191252⟩, True.intro⟩, True.intro⟩, step191253⟩, step191254⟩, step191255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191256 : Forces 13 101 12 [1,6,9,8,0,4,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191257 : Forces 13 101 12 [1,6,9,8,11,4,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step191258 : Forces 13 101 12 [1,6,9,8,0,4,11,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step279228 : Forces 13 101 13 [1,6,9,8,0,4,0,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279229 : Forces 13 101 13 [1,6,9,8,12,4,0,10,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step279230 : Forces 13 101 13 [1,6,9,8,0,4,12,10,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step279231 : Forces 13 101 13 [1,6,9,8,0,4,0,10,11,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191259 : Forces 13 101 12 [1,6,9,8,0,4,0,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step279228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279229⟩, True.intro⟩, step279230⟩, True.intro⟩, True.intro⟩, step279231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191260 : Forces 13 101 12 [1,6,9,8,0,4,0,10,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120175 : Forces 13 101 11 [1,6,9,8,0,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191257⟩, True.intro⟩, step191258⟩, True.intro⟩, step191259⟩, step191260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191261 : Forces 13 101 12 [1,6,9,8,0,4,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191262 : Forces 13 101 12 [1,6,9,8,11,4,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step191263 : Forces 13 101 12 [1,6,9,8,0,4,11,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step279232 : Forces 13 101 13 [1,6,9,8,0,4,0,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279233 : Forces 13 101 13 [1,6,9,8,12,4,0,11,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step279234 : Forces 13 101 13 [1,6,9,8,0,4,12,11,10,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step279235 : Forces 13 101 13 [1,6,9,8,0,4,0,11,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191264 : Forces 13 101 12 [1,6,9,8,0,4,0,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step279232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279233⟩, True.intro⟩, step279234⟩, True.intro⟩, True.intro⟩, step279235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191265 : Forces 13 101 12 [1,6,9,8,0,4,0,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120176 : Forces 13 101 11 [1,6,9,8,0,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191262⟩, True.intro⟩, step191263⟩, step191264⟩, True.intro⟩, step191265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120177 : Forces 13 101 11 [1,6,9,8,0,4,0,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65343 : Forces 13 101 10 [1,6,9,8,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120173⟩, True.intro⟩, step120174⟩, step120175⟩, step120176⟩, step120177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120178 : Forces 13 101 11 [1,6,0,8,9,4,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step120179 : Forces 13 101 11 [1,6,10,8,9,4,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step191266 : Forces 13 101 12 [1,6,0,8,9,4,10,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step191267 : Forces 13 101 12 [1,6,11,8,9,4,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step191268 : Forces 13 101 12 [1,6,0,8,9,4,10,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step279236 : Forces 13 101 13 [1,6,0,8,9,4,10,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279237 : Forces 13 101 13 [1,6,12,8,9,4,10,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step279238 : Forces 13 101 13 [1,6,0,8,9,4,10,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step279239 : Forces 13 101 13 [1,6,0,8,9,4,10,0,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191269 : Forces 13 101 12 [1,6,0,8,9,4,10,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step279236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279238⟩, True.intro⟩, step279239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191270 : Forces 13 101 12 [1,6,0,8,9,4,10,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120180 : Forces 13 101 11 [1,6,0,8,9,4,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191268⟩, step191269⟩, step191270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191271 : Forces 13 101 12 [1,6,0,8,9,4,0,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step191272 : Forces 13 101 12 [1,6,11,8,9,4,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step191273 : Forces 13 101 12 [1,6,0,8,9,4,11,10,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step191274 : Forces 13 101 12 [1,6,0,8,9,4,0,10,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step191275 : Forces 13 101 12 [1,6,0,8,9,4,0,10,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120181 : Forces 13 101 11 [1,6,0,8,9,4,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191273⟩, True.intro⟩, step191274⟩, step191275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191276 : Forces 13 101 12 [1,6,0,8,9,4,0,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191277 : Forces 13 101 12 [1,6,11,8,9,4,0,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step279240 : Forces 13 101 13 [1,6,0,8,9,4,11,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279241 : Forces 13 101 13 [1,6,12,8,9,4,11,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411178 : Forces 13 101 15 [1,6,0,8,9,4,11,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411179 : Forces 13 101 15 [1,6,14,8,9,4,11,12,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step411180 : Forces 13 101 15 [1,6,0,8,9,4,11,12,10,14,2,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step363150 : Forces 13 101 14 [1,6,0,8,9,4,11,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step411178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279242 : Forces 13 101 13 [1,6,0,8,9,4,11,12,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363150
  decide +kernel

theorem step279243 : Forces 13 101 13 [1,6,0,8,9,4,11,0,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191278 : Forces 13 101 12 [1,6,0,8,9,4,11,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step279240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279242⟩, True.intro⟩, step279243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191279 : Forces 13 101 12 [1,6,0,8,9,4,0,11,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step191280 : Forces 13 101 12 [1,6,0,8,9,4,0,0,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120182 : Forces 13 101 11 [1,6,0,8,9,4,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191278⟩, step191279⟩, True.intro⟩, step191280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120183 : Forces 13 101 11 [1,6,0,8,9,4,0,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step65344 : Forces 13 101 10 [1,6,0,8,9,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120180⟩, step120181⟩, step120182⟩, step120183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120184 : Forces 13 101 11 [1,6,0,8,0,4,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step191281 : Forces 13 101 12 [1,6,10,8,0,4,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step191282 : Forces 13 101 12 [1,6,10,8,11,4,9,0,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step191283 : Forces 13 101 12 [1,6,10,8,0,4,9,11,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step279244 : Forces 13 101 13 [1,6,10,8,0,4,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279245 : Forces 13 101 13 [1,6,10,8,12,4,9,0,11,0,2,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step279246 : Forces 13 101 13 [1,6,10,8,0,4,9,12,11,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step279247 : Forces 13 101 13 [1,6,10,8,0,4,9,0,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191284 : Forces 13 101 12 [1,6,10,8,0,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step279244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279245⟩, True.intro⟩, True.intro⟩, step279246⟩, True.intro⟩, step279247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191285 : Forces 13 101 12 [1,6,10,8,0,4,9,0,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120185 : Forces 13 101 11 [1,6,10,8,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191282⟩, True.intro⟩, True.intro⟩, step191283⟩, step191284⟩, step191285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191286 : Forces 13 101 12 [1,6,0,8,10,4,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step191287 : Forces 13 101 12 [1,6,11,8,10,4,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step279248 : Forces 13 101 13 [1,6,0,8,10,4,9,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step279249 : Forces 13 101 13 [1,6,12,8,10,4,9,11,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step279250 : Forces 13 101 13 [1,6,0,8,10,4,9,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step279251 : Forces 13 101 13 [1,6,0,8,10,4,9,11,0,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191288 : Forces 13 101 12 [1,6,0,8,10,4,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step279248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279250⟩, step279251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279252 : Forces 13 101 13 [1,6,0,8,10,4,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279253 : Forces 13 101 13 [1,6,12,8,10,4,9,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step279254 : Forces 13 101 13 [1,6,0,8,10,4,9,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step279255 : Forces 13 101 13 [1,6,0,8,10,4,9,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191289 : Forces 13 101 12 [1,6,0,8,10,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step279252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279254⟩, True.intro⟩, step279255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191290 : Forces 13 101 12 [1,6,0,8,10,4,9,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120186 : Forces 13 101 11 [1,6,0,8,10,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step191286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191288⟩, step191289⟩, step191290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191291 : Forces 13 101 12 [1,6,0,8,0,4,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step191292 : Forces 13 101 12 [1,6,11,8,0,4,9,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step191293 : Forces 13 101 12 [1,6,0,8,11,4,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step279256 : Forces 13 101 13 [1,6,0,8,0,4,9,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279257 : Forces 13 101 13 [1,6,12,8,0,4,9,10,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step411181 : Forces 13 101 15 [1,6,0,8,12,4,9,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411182 : Forces 13 101 15 [1,6,14,8,12,4,9,10,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step411183 : Forces 13 101 15 [1,6,0,8,12,4,9,10,11,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363151 : Forces 13 101 14 [1,6,0,8,12,4,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step411181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279258 : Forces 13 101 13 [1,6,0,8,12,4,9,10,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363151
  decide +kernel

theorem step279259 : Forces 13 101 13 [1,6,0,8,0,4,9,10,11,12,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step191294 : Forces 13 101 12 [1,6,0,8,0,4,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step279256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279257⟩, True.intro⟩, step279258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191295 : Forces 13 101 12 [1,6,0,8,0,4,9,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120187 : Forces 13 101 11 [1,6,0,8,0,4,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step191291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191292⟩, True.intro⟩, step191293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191294⟩, step191295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191296 : Forces 13 101 12 [1,6,0,8,0,4,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step279260 : Forces 13 101 13 [1,6,11,8,0,4,9,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279261 : Forces 13 101 13 [1,6,11,8,12,4,9,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step279262 : Forces 13 101 13 [1,6,11,8,0,4,9,12,10,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step279263 : Forces 13 101 13 [1,6,11,8,0,4,9,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191297 : Forces 13 101 12 [1,6,11,8,0,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step279260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279261⟩, True.intro⟩, True.intro⟩, step279262⟩, True.intro⟩, step279263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279264 : Forces 13 101 13 [1,6,0,8,11,4,9,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279265 : Forces 13 101 13 [1,6,12,8,11,4,9,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step411184 : Forces 13 101 15 [1,6,0,8,11,4,9,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411185 : Forces 13 101 15 [1,6,14,8,11,4,9,12,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step411186 : Forces 13 101 15 [1,6,0,8,11,4,9,12,10,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step363152 : Forces 13 101 14 [1,6,0,8,11,4,9,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step411184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279266 : Forces 13 101 13 [1,6,0,8,11,4,9,12,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363152
  decide +kernel

theorem step279267 : Forces 13 101 13 [1,6,0,8,11,4,9,0,10,12,2,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step191298 : Forces 13 101 12 [1,6,0,8,11,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step279264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279266⟩, True.intro⟩, step279267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279268 : Forces 13 101 13 [1,6,0,8,0,4,9,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279269 : Forces 13 101 13 [1,6,12,8,0,4,9,11,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step279270 : Forces 13 101 13 [1,6,0,8,12,4,9,11,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step279271 : Forces 13 101 13 [1,6,0,8,0,4,9,11,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step191299 : Forces 13 101 12 [1,6,0,8,0,4,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step279268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279269⟩, True.intro⟩, step279270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191300 : Forces 13 101 12 [1,6,0,8,0,4,9,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120188 : Forces 13 101 11 [1,6,0,8,0,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step191296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191297⟩, True.intro⟩, step191298⟩, True.intro⟩, True.intro⟩, step191299⟩, True.intro⟩, step191300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120189 : Forces 13 101 11 [1,6,0,8,0,4,9,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step65345 : Forces 13 101 10 [1,6,0,8,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120185⟩, True.intro⟩, step120186⟩, True.intro⟩, True.intro⟩, step120187⟩, step120188⟩, step120189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120190 : Forces 13 101 11 [1,6,0,8,0,4,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191301 : Forces 13 101 12 [1,6,10,8,0,4,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191302 : Forces 13 101 12 [1,6,10,8,11,4,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step191303 : Forces 13 101 12 [1,6,10,8,0,4,11,9,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step279272 : Forces 13 101 13 [1,6,10,8,0,4,0,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279273 : Forces 13 101 13 [1,6,10,8,12,4,0,9,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step279274 : Forces 13 101 13 [1,6,10,8,0,4,12,9,11,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step279275 : Forces 13 101 13 [1,6,10,8,0,4,0,9,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191304 : Forces 13 101 12 [1,6,10,8,0,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step279272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279273⟩, True.intro⟩, step279274⟩, True.intro⟩, True.intro⟩, step279275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191305 : Forces 13 101 12 [1,6,10,8,0,4,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120191 : Forces 13 101 11 [1,6,10,8,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191302⟩, True.intro⟩, step191303⟩, True.intro⟩, step191304⟩, step191305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191306 : Forces 13 101 12 [1,6,0,8,10,4,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step191307 : Forces 13 101 12 [1,6,11,8,10,4,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step279276 : Forces 13 101 13 [1,6,0,8,10,4,11,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step279277 : Forces 13 101 13 [1,6,12,8,10,4,11,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step363153 : Forces 13 101 14 [1,6,0,8,10,4,11,9,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363154 : Forces 13 101 14 [1,6,13,8,10,4,11,9,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step363155 : Forces 13 101 14 [1,6,0,8,10,4,11,9,12,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279278 : Forces 13 101 13 [1,6,0,8,10,4,11,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step363153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279279 : Forces 13 101 13 [1,6,0,8,10,4,11,9,0,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191308 : Forces 13 101 12 [1,6,0,8,10,4,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step279276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279278⟩, step279279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279280 : Forces 13 101 13 [1,6,0,8,10,4,0,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279281 : Forces 13 101 13 [1,6,12,8,10,4,0,9,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step363156 : Forces 13 101 14 [1,6,0,8,10,4,12,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363157 : Forces 13 101 14 [1,6,13,8,10,4,12,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363158 : Forces 13 101 14 [1,6,0,8,10,4,12,9,11,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279282 : Forces 13 101 13 [1,6,0,8,10,4,12,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step363156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279283 : Forces 13 101 13 [1,6,0,8,10,4,0,9,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191309 : Forces 13 101 12 [1,6,0,8,10,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step279280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279282⟩, True.intro⟩, True.intro⟩, step279283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279284 : Forces 13 101 13 [1,6,0,8,10,4,0,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step279285 : Forces 13 101 13 [1,6,12,8,10,4,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step279286 : Forces 13 101 13 [1,6,0,8,10,4,12,9,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step435410 : Forces 13 101 16 [1,6,0,8,10,4,0,9,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step435411 : Forces 13 101 16 [1,6,15,8,10,4,0,9,12,11,2,3] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step435412 : Forces 13 101 16 [1,6,0,8,10,4,15,9,12,11,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step411187 : Forces 13 101 15 [1,6,0,8,10,4,0,9,12,11,2,3] [] Required := by
  refine splitGap ?_ step435410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363159 : Forces 13 101 14 [1,6,0,8,10,4,0,9,12,11,2,3] [] Required := by
  refine advance 4 6 ?_ step411187
  decide +kernel

theorem step279287 : Forces 13 101 13 [1,6,0,8,10,4,0,9,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363159
  decide +kernel

theorem step191310 : Forces 13 101 12 [1,6,0,8,10,4,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step279284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279286⟩, True.intro⟩, step279287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120192 : Forces 13 101 11 [1,6,0,8,10,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191308⟩, True.intro⟩, step191309⟩, step191310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191311 : Forces 13 101 12 [1,6,0,8,0,4,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step191312 : Forces 13 101 12 [1,6,11,8,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step191313 : Forces 13 101 12 [1,6,0,8,11,4,10,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step279288 : Forces 13 101 13 [1,6,0,8,0,4,10,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279289 : Forces 13 101 13 [1,6,12,8,0,4,10,9,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step279290 : Forces 13 101 13 [1,6,0,8,12,4,10,9,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step279291 : Forces 13 101 13 [1,6,0,8,0,4,10,9,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191314 : Forces 13 101 12 [1,6,0,8,0,4,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step279288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279289⟩, True.intro⟩, step279290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279292 : Forces 13 101 13 [1,6,0,8,0,4,10,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step279293 : Forces 13 101 13 [1,6,12,8,0,4,10,9,0,11,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step279294 : Forces 13 101 13 [1,6,0,8,12,4,10,9,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279295 : Forces 13 101 13 [1,6,0,8,0,4,10,9,12,11,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step191315 : Forces 13 101 12 [1,6,0,8,0,4,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step279292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279293⟩, True.intro⟩, step279294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120193 : Forces 13 101 11 [1,6,0,8,0,4,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191312⟩, True.intro⟩, step191313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191314⟩, step191315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191316 : Forces 13 101 12 [1,6,0,8,0,4,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191317 : Forces 13 101 12 [1,6,11,8,0,4,0,9,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step191318 : Forces 13 101 12 [1,6,0,8,11,4,0,9,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step279296 : Forces 13 101 13 [1,6,0,8,0,4,11,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279297 : Forces 13 101 13 [1,6,12,8,0,4,11,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step279298 : Forces 13 101 13 [1,6,0,8,12,4,11,9,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step279299 : Forces 13 101 13 [1,6,0,8,0,4,11,9,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step191319 : Forces 13 101 12 [1,6,0,8,0,4,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step279296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279297⟩, True.intro⟩, step279298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279300 : Forces 13 101 13 [1,6,0,8,0,4,0,9,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279301 : Forces 13 101 13 [1,6,12,8,0,4,0,9,10,11,2,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step279302 : Forces 13 101 13 [1,6,0,8,12,4,0,9,10,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279303 : Forces 13 101 13 [1,6,0,8,0,4,12,9,10,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step191320 : Forces 13 101 12 [1,6,0,8,0,4,0,9,10,11,2,3] [] Required := by
  refine splitGap ?_ step279300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279301⟩, True.intro⟩, step279302⟩, True.intro⟩, step279303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120194 : Forces 13 101 11 [1,6,0,8,0,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step191316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191317⟩, True.intro⟩, step191318⟩, True.intro⟩, step191319⟩, True.intro⟩, True.intro⟩, step191320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191321 : Forces 13 101 12 [1,6,0,8,0,4,0,9,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191322 : Forces 13 101 12 [1,6,11,8,0,4,0,9,0,10,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step191323 : Forces 13 101 12 [1,6,0,8,11,4,0,9,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step191324 : Forces 13 101 12 [1,6,0,8,0,4,11,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step363160 : Forces 13 101 14 [1,6,0,8,0,4,0,9,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step363161 : Forces 13 101 14 [1,6,13,8,0,4,0,9,11,10,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step363162 : Forces 13 101 14 [1,6,0,8,13,4,0,9,11,10,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step363163 : Forces 13 101 14 [1,6,0,8,0,4,13,9,11,10,2,3] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step279304 : Forces 13 101 13 [1,6,0,8,0,4,0,9,11,10,2,3] [] Required := by
  refine splitGap ?_ step363160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363161⟩, True.intro⟩, step363162⟩, True.intro⟩, step363163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191325 : Forces 13 101 12 [1,6,0,8,0,4,0,9,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step279304
  decide +kernel

theorem step120195 : Forces 13 101 11 [1,6,0,8,0,4,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step191321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191322⟩, True.intro⟩, step191323⟩, True.intro⟩, step191324⟩, True.intro⟩, step191325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65346 : Forces 13 101 10 [1,6,0,8,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120191⟩, True.intro⟩, step120192⟩, True.intro⟩, step120193⟩, True.intro⟩, step120194⟩, step120195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120196 : Forces 13 101 11 [1,6,0,8,0,4,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191326 : Forces 13 101 12 [1,6,10,8,0,4,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191327 : Forces 13 101 12 [1,6,10,8,11,4,0,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step279305 : Forces 13 101 13 [1,6,10,8,0,4,11,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279306 : Forces 13 101 13 [1,6,10,8,12,4,11,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step363164 : Forces 13 101 14 [1,6,10,8,0,4,11,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step363165 : Forces 13 101 14 [1,6,10,8,13,4,11,12,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step363166 : Forces 13 101 14 [1,6,10,8,0,4,11,12,9,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step279307 : Forces 13 101 13 [1,6,10,8,0,4,11,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step363164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279308 : Forces 13 101 13 [1,6,10,8,0,4,11,0,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191328 : Forces 13 101 12 [1,6,10,8,0,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step279305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279306⟩, True.intro⟩, True.intro⟩, step279307⟩, True.intro⟩, step279308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279309 : Forces 13 101 13 [1,6,10,8,0,4,0,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279310 : Forces 13 101 13 [1,6,10,8,12,4,0,11,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step279311 : Forces 13 101 13 [1,6,10,8,0,4,12,11,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step279312 : Forces 13 101 13 [1,6,10,8,0,4,0,11,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191329 : Forces 13 101 12 [1,6,10,8,0,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step279309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279310⟩, True.intro⟩, step279311⟩, True.intro⟩, True.intro⟩, step279312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191330 : Forces 13 101 12 [1,6,10,8,0,4,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120197 : Forces 13 101 11 [1,6,10,8,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191327⟩, True.intro⟩, step191328⟩, step191329⟩, True.intro⟩, step191330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191331 : Forces 13 101 12 [1,6,0,8,10,4,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191332 : Forces 13 101 12 [1,6,11,8,10,4,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step279313 : Forces 13 101 13 [1,6,0,8,10,4,11,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279314 : Forces 13 101 13 [1,6,12,8,10,4,11,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step363167 : Forces 13 101 14 [1,6,0,8,10,4,11,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363168 : Forces 13 101 14 [1,6,13,8,10,4,11,12,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step363169 : Forces 13 101 14 [1,6,0,8,10,4,11,12,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279315 : Forces 13 101 13 [1,6,0,8,10,4,11,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step363167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279316 : Forces 13 101 13 [1,6,0,8,10,4,11,0,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191333 : Forces 13 101 12 [1,6,0,8,10,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step279313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279315⟩, True.intro⟩, step279316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279317 : Forces 13 101 13 [1,6,0,8,10,4,0,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279318 : Forces 13 101 13 [1,6,12,8,10,4,0,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step363170 : Forces 13 101 14 [1,6,0,8,10,4,12,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363171 : Forces 13 101 14 [1,6,13,8,10,4,12,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363172 : Forces 13 101 14 [1,6,0,8,10,4,12,11,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279319 : Forces 13 101 13 [1,6,0,8,10,4,12,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279320 : Forces 13 101 13 [1,6,0,8,10,4,0,11,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191334 : Forces 13 101 12 [1,6,0,8,10,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step279317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279319⟩, True.intro⟩, True.intro⟩, step279320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191335 : Forces 13 101 12 [1,6,0,8,10,4,0,0,9,11,2,3] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step120198 : Forces 13 101 11 [1,6,0,8,10,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191333⟩, step191334⟩, True.intro⟩, step191335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191336 : Forces 13 101 12 [1,6,0,8,0,4,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step279321 : Forces 13 101 13 [1,6,11,8,0,4,10,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279322 : Forces 13 101 13 [1,6,11,8,12,4,10,0,9,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step279323 : Forces 13 101 13 [1,6,11,8,0,4,10,12,9,0,2,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step279324 : Forces 13 101 13 [1,6,11,8,0,4,10,0,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191337 : Forces 13 101 12 [1,6,11,8,0,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step279321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279322⟩, True.intro⟩, True.intro⟩, step279323⟩, True.intro⟩, step279324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279325 : Forces 13 101 13 [1,6,0,8,11,4,10,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279326 : Forces 13 101 13 [1,6,12,8,11,4,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step363173 : Forces 13 101 14 [1,6,0,8,11,4,10,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363174 : Forces 13 101 14 [1,6,13,8,11,4,10,12,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step363175 : Forces 13 101 14 [1,6,0,8,11,4,10,12,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step279327 : Forces 13 101 13 [1,6,0,8,11,4,10,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step363173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279328 : Forces 13 101 13 [1,6,0,8,11,4,10,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191338 : Forces 13 101 12 [1,6,0,8,11,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step279325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279327⟩, True.intro⟩, step279328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279329 : Forces 13 101 13 [1,6,0,8,0,4,10,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279330 : Forces 13 101 13 [1,6,12,8,0,4,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step279331 : Forces 13 101 13 [1,6,0,8,12,4,10,11,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step279332 : Forces 13 101 13 [1,6,0,8,0,4,10,11,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191339 : Forces 13 101 12 [1,6,0,8,0,4,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step279329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279330⟩, True.intro⟩, step279331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279333 : Forces 13 101 13 [1,6,0,8,0,4,10,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step279334 : Forces 13 101 13 [1,6,12,8,0,4,10,0,9,11,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step279335 : Forces 13 101 13 [1,6,0,8,12,4,10,0,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279336 : Forces 13 101 13 [1,6,0,8,0,4,10,12,9,11,2,3] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step191340 : Forces 13 101 12 [1,6,0,8,0,4,10,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step279333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279334⟩, True.intro⟩, step279335⟩, True.intro⟩, True.intro⟩, step279336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120199 : Forces 13 101 11 [1,6,0,8,0,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191337⟩, True.intro⟩, step191338⟩, True.intro⟩, True.intro⟩, step191339⟩, True.intro⟩, step191340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191341 : Forces 13 101 12 [1,6,0,8,0,4,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191342 : Forces 13 101 12 [1,6,11,8,0,4,0,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step191343 : Forces 13 101 12 [1,6,0,8,11,4,0,10,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step279337 : Forces 13 101 13 [1,6,0,8,0,4,11,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279338 : Forces 13 101 13 [1,6,12,8,0,4,11,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step363176 : Forces 13 101 14 [1,6,0,8,12,4,11,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363177 : Forces 13 101 14 [1,6,13,8,12,4,11,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step363178 : Forces 13 101 14 [1,6,0,8,12,4,11,10,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279339 : Forces 13 101 13 [1,6,0,8,12,4,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step363176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279340 : Forces 13 101 13 [1,6,0,8,0,4,11,10,9,12,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step191344 : Forces 13 101 12 [1,6,0,8,0,4,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step279337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279338⟩, True.intro⟩, step279339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279341 : Forces 13 101 13 [1,6,0,8,0,4,0,10,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279342 : Forces 13 101 13 [1,6,12,8,0,4,0,10,9,11,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step279343 : Forces 13 101 13 [1,6,0,8,12,4,0,10,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279344 : Forces 13 101 13 [1,6,0,8,0,4,12,10,9,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step191345 : Forces 13 101 12 [1,6,0,8,0,4,0,10,9,11,2,3] [] Required := by
  refine splitGap ?_ step279341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279342⟩, True.intro⟩, step279343⟩, True.intro⟩, step279344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120200 : Forces 13 101 11 [1,6,0,8,0,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step191341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191342⟩, True.intro⟩, step191343⟩, True.intro⟩, step191344⟩, True.intro⟩, True.intro⟩, step191345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191346 : Forces 13 101 12 [1,6,0,8,0,4,0,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191347 : Forces 13 101 12 [1,6,11,8,0,4,0,0,9,10,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step191348 : Forces 13 101 12 [1,6,0,8,11,4,0,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step191349 : Forces 13 101 12 [1,6,0,8,0,4,11,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step191350 : Forces 13 101 12 [1,6,0,8,0,4,0,11,9,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step120201 : Forces 13 101 11 [1,6,0,8,0,4,0,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step191346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191347⟩, True.intro⟩, step191348⟩, True.intro⟩, step191349⟩, step191350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65347 : Forces 13 101 10 [1,6,0,8,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120197⟩, True.intro⟩, step120198⟩, True.intro⟩, step120199⟩, step120200⟩, True.intro⟩, step120201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120202 : Forces 13 101 11 [1,6,0,8,0,4,0,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step120203 : Forces 13 101 11 [1,6,10,8,0,4,0,0,0,9,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x194d120e61a3148),(1666,p 0x4d13c7398314a),(1667,p 0x4210)] ?_
  decide +kernel

theorem step120204 : Forces 13 101 11 [1,6,0,8,10,4,0,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step120205 : Forces 13 101 11 [1,6,0,8,0,4,10,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step279345 : Forces 13 101 13 [1,6,0,8,0,4,0,10,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279346 : Forces 13 101 13 [1,6,12,8,0,4,0,10,0,9,2,3] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61e3148)] ?_
  decide +kernel

theorem step363179 : Forces 13 101 14 [1,6,0,8,12,4,0,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step363180 : Forces 13 101 14 [1,6,13,8,12,4,0,10,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step363181 : Forces 13 101 14 [1,6,0,8,12,4,13,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step363182 : Forces 13 101 14 [1,6,0,8,12,4,0,10,13,9,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step279347 : Forces 13 101 13 [1,6,0,8,12,4,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step363179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363181⟩, True.intro⟩, step363182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363183 : Forces 13 101 14 [1,6,0,8,0,4,12,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step435413 : Forces 13 101 16 [1,6,13,8,0,4,12,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435414 : Forces 13 101 16 [1,6,13,8,15,4,12,10,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step435415 : Forces 13 101 16 [1,6,13,8,0,4,12,10,15,9,2,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step411188 : Forces 13 101 15 [1,6,13,8,0,4,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363184 : Forces 13 101 14 [1,6,13,8,0,4,12,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411188
  decide +kernel

theorem step363185 : Forces 13 101 14 [1,6,0,8,13,4,12,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step363186 : Forces 13 101 14 [1,6,0,8,0,4,12,10,13,9,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step279348 : Forces 13 101 13 [1,6,0,8,0,4,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step363183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363184⟩, True.intro⟩, step363185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363187 : Forces 13 101 14 [1,6,0,8,0,4,0,10,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step363188 : Forces 13 101 14 [1,6,13,8,0,4,0,10,12,9,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step363189 : Forces 13 101 14 [1,6,0,8,13,4,0,10,12,9,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step363190 : Forces 13 101 14 [1,6,0,8,0,4,13,10,12,9,2,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step279349 : Forces 13 101 13 [1,6,0,8,0,4,0,10,12,9,2,3] [] Required := by
  refine splitGap ?_ step363187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363188⟩, True.intro⟩, step363189⟩, True.intro⟩, step363190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191351 : Forces 13 101 12 [1,6,0,8,0,4,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step279345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279346⟩, True.intro⟩, step279347⟩, True.intro⟩, step279348⟩, True.intro⟩, step279349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120206 : Forces 13 101 11 [1,6,0,8,0,4,0,10,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step191351
  decide +kernel

theorem step279350 : Forces 13 101 13 [1,6,0,8,0,4,0,0,10,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279351 : Forces 13 101 13 [1,6,12,8,0,4,0,0,10,9,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step279352 : Forces 13 101 13 [1,6,0,8,12,4,0,0,10,9,2,3] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step363191 : Forces 13 101 14 [1,6,0,8,0,4,12,0,10,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step363192 : Forces 13 101 14 [1,6,13,8,0,4,12,0,10,9,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step363193 : Forces 13 101 14 [1,6,0,8,13,4,12,0,10,9,2,3] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step435416 : Forces 13 101 16 [1,6,0,8,0,4,12,13,10,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435417 : Forces 13 101 16 [1,6,15,8,0,4,12,13,10,9,2,3] [] Required := by
  refine collision 1 3 8 11 21 ?_
  decide +kernel

theorem step435418 : Forces 13 101 16 [1,6,0,8,15,4,12,13,10,9,2,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step411189 : Forces 13 101 15 [1,6,0,8,0,4,12,13,10,9,2,3] [] Required := by
  refine splitGap ?_ step435416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435417⟩, True.intro⟩, step435418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363194 : Forces 13 101 14 [1,6,0,8,0,4,12,13,10,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411189
  decide +kernel

theorem step279353 : Forces 13 101 13 [1,6,0,8,0,4,12,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step363191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363192⟩, True.intro⟩, step363193⟩, True.intro⟩, True.intro⟩, step363194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279354 : Forces 13 101 13 [1,6,0,8,0,4,0,12,10,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step191352 : Forces 13 101 12 [1,6,0,8,0,4,0,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step279350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279351⟩, True.intro⟩, step279352⟩, True.intro⟩, step279353⟩, step279354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120207 : Forces 13 101 11 [1,6,0,8,0,4,0,0,10,9,2,3] [] Required := by
  refine advance 9 11 ?_ step191352
  decide +kernel

theorem step65348 : Forces 13 101 10 [1,6,0,8,0,4,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step120202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120203⟩, True.intro⟩, step120204⟩, True.intro⟩, step120205⟩, step120206⟩, step120207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30869 : Forces 13 101 9 [1,6,0,8,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65343⟩, True.intro⟩, step65344⟩, True.intro⟩, step65345⟩, step65346⟩, step65347⟩, step65348⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

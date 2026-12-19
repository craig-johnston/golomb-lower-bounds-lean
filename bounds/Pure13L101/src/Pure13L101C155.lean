import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10973 : Forces 13 101 8 [1,2,0,0,0,0,0,6,5,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c52462904d344f2c518828c2),(1,p 0xcb262924d13cd24418820c2),(1,p 0x32629444f34b1c318818c2)] ?_
  decide +kernel

theorem step10974 : Forces 13 101 8 [1,2,7,0,0,0,0,6,5,0,0,4] [] Required := by
  refine priced 10001 [(66,p 0xcb2629231482a9a668c41862083102),(789,p 0xcb2629231482a9a668a41852082902),(66,p 0xcb2629231482699e68a41852082902),(66,p 0xcb2529229482689a58841842082102),(526,p 0x19294a1e6962108),(132,p 0x62d63c63182108),(526,p 0x18b5863182108)] ?_
  decide +kernel

theorem step10975 : Forces 13 101 8 [1,2,0,7,0,0,0,6,5,0,0,4] [] Required := by
  refine priced 10005 [(219,p 0xcb2629231482a9a2394834618830c2),(601,p 0xcb2629231482a9a239482c518828c2),(164,p 0xcb262922d482699a314824418820c2),(164,p 0x65729492689a294824418820c2),(327,p 0xb5ac318c)] ?_
  decide +kernel

theorem step10976 : Forces 13 101 8 [1,2,0,0,7,0,0,6,5,0,0,4] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step10977 : Forces 13 101 8 [1,2,0,0,0,7,0,6,5,0,0,4] [] Required := by
  refine priced 10004 [(101,p 0xcb2629231482e51cc4d134618830c2),(101,p 0xcb2629231482a49cc4cf34618830c2),(657,p 0xcb2629231482a49cc44d2c518828c2),(202,p 0xcb25a9229482649cc3cd24418820c2),(151,p 0xc5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step10978 : Forces 13 101 8 [1,2,0,0,0,0,7,6,5,0,0,4] [] Required := by
  refine priced 10003 [(247,p 0xcb26292314818a3954d134618830c2),(494,p 0xcb26292314816a3954cf2c518828c2),(864,p 0xc94a50d2c91c318818c2)] ?_
  decide +kernel

theorem step10979 : Forces 13 101 8 [1,2,0,0,0,0,0,6,5,7,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step10980 : Forces 13 101 8 [1,2,0,0,0,0,0,6,5,0,7,4] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step4344 : Forces 13 101 7 [1,2,0,0,0,0,0,6,5,0,0,4] [] Required := by
  refine splitGap ?_ step10973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10974⟩, step10975⟩, step10976⟩, step10977⟩, step10978⟩, True.intro⟩, True.intro⟩, step10979⟩, step10980⟩, True.intro⟩
  decide +kernel

theorem step4345 : Forces 13 101 7 [1,2,0,0,0,0,0,0,5,6,0,4] [] Required := by
  refine priced 9996 [(256,p 0x19316a18b4995d54cf34618830c2),(1026,p 0x19316a18b4954cf3cd24418820c2),(256,p 0x19316a18b4954cf3cb1c318818c2),(257,p 0x79a294a)] ?_
  decide +kernel

theorem step10981 : Forces 13 101 8 [1,2,0,0,0,0,0,0,5,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step10982 : Forces 13 101 8 [1,2,7,0,0,0,0,0,5,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step24209 : Forces 13 101 9 [1,2,0,7,0,0,0,0,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step24210 : Forces 13 101 9 [1,2,8,7,0,0,0,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step54240 : Forces 13 101 10 [1,2,0,7,8,0,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step54241 : Forces 13 101 10 [1,2,9,7,8,0,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step170679 : Forces 13 101 12 [1,2,0,7,8,9,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step170680 : Forces 13 101 12 [1,2,11,7,8,9,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258308 : Forces 13 101 13 [1,2,0,7,8,9,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258309 : Forces 13 101 13 [1,2,12,7,8,9,11,0,5,0,6,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step258310 : Forces 13 101 13 [1,2,0,7,8,9,11,12,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258311 : Forces 13 101 13 [1,2,0,7,8,9,11,0,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step170681 : Forces 13 101 12 [1,2,0,7,8,9,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258310⟩, True.intro⟩, step258311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258312 : Forces 13 101 13 [1,2,0,7,8,9,0,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258313 : Forces 13 101 13 [1,2,12,7,8,9,0,11,5,0,6,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step258314 : Forces 13 101 13 [1,2,0,7,8,9,12,11,5,0,6,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step258315 : Forces 13 101 13 [1,2,0,7,8,9,0,11,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step170682 : Forces 13 101 12 [1,2,0,7,8,9,0,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step258312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258314⟩, True.intro⟩, True.intro⟩, step258315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170683 : Forces 13 101 12 [1,2,0,7,8,9,0,0,5,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step105226 : Forces 13 101 11 [1,2,0,7,8,9,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170681⟩, step170682⟩, True.intro⟩, step170683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54242 : Forces 13 101 10 [1,2,0,7,8,9,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105226
  decide +kernel

theorem step170684 : Forces 13 101 12 [1,2,0,7,8,0,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170685 : Forces 13 101 12 [1,2,11,7,8,0,9,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step258316 : Forces 13 101 13 [1,2,0,7,8,11,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258317 : Forces 13 101 13 [1,2,12,7,8,11,9,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step258318 : Forces 13 101 13 [1,2,0,7,8,11,9,12,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step350935 : Forces 13 101 14 [1,2,0,7,8,11,9,0,5,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350936 : Forces 13 101 14 [1,2,13,7,8,11,9,0,5,12,6,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step350937 : Forces 13 101 14 [1,2,0,7,8,11,9,13,5,12,6,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step258319 : Forces 13 101 13 [1,2,0,7,8,11,9,0,5,12,6,4] [] Required := by
  refine splitGap ?_ step350935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170686 : Forces 13 101 12 [1,2,0,7,8,11,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258318⟩, True.intro⟩, step258319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170687 : Forces 13 101 12 [1,2,0,7,8,0,9,11,5,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step258320 : Forces 13 101 13 [1,2,0,7,8,0,9,0,5,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step258321 : Forces 13 101 13 [1,2,12,7,8,0,9,0,5,11,6,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step258322 : Forces 13 101 13 [1,2,0,7,8,12,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step258323 : Forces 13 101 13 [1,2,0,7,8,0,9,12,5,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step170688 : Forces 13 101 12 [1,2,0,7,8,0,9,0,5,11,6,4] [] Required := by
  refine splitGap ?_ step258320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258321⟩, True.intro⟩, True.intro⟩, step258322⟩, True.intro⟩, step258323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105227 : Forces 13 101 11 [1,2,0,7,8,0,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170685⟩, True.intro⟩, True.intro⟩, step170686⟩, True.intro⟩, step170687⟩, True.intro⟩, step170688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54243 : Forces 13 101 10 [1,2,0,7,8,0,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105227
  decide +kernel

theorem step54244 : Forces 13 101 10 [1,2,0,7,8,0,0,9,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step54245 : Forces 13 101 10 [1,2,0,7,8,0,0,0,5,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step24211 : Forces 13 101 9 [1,2,0,7,8,0,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54241⟩, True.intro⟩, True.intro⟩, step54242⟩, step54243⟩, step54244⟩, True.intro⟩, step54245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54246 : Forces 13 101 10 [1,2,0,7,0,8,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54247 : Forces 13 101 10 [1,2,9,7,0,8,0,0,5,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step170689 : Forces 13 101 12 [1,2,0,7,9,8,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step170690 : Forces 13 101 12 [1,2,11,7,9,8,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step258324 : Forces 13 101 13 [1,2,0,7,9,8,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258325 : Forces 13 101 13 [1,2,12,7,9,8,11,0,5,0,6,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step258326 : Forces 13 101 13 [1,2,0,7,9,8,11,12,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258327 : Forces 13 101 13 [1,2,0,7,9,8,11,0,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step170691 : Forces 13 101 12 [1,2,0,7,9,8,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258326⟩, True.intro⟩, step258327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170692 : Forces 13 101 12 [1,2,0,7,9,8,0,11,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step170693 : Forces 13 101 12 [1,2,0,7,9,8,0,0,5,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step105228 : Forces 13 101 11 [1,2,0,7,9,8,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170691⟩, step170692⟩, True.intro⟩, step170693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54248 : Forces 13 101 10 [1,2,0,7,9,8,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105228
  decide +kernel

theorem step170694 : Forces 13 101 12 [1,2,0,7,0,8,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step170695 : Forces 13 101 12 [1,2,11,7,0,8,9,0,5,0,6,4] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step258328 : Forces 13 101 13 [1,2,0,7,11,8,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258329 : Forces 13 101 13 [1,2,12,7,11,8,9,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step258330 : Forces 13 101 13 [1,2,0,7,11,8,9,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258331 : Forces 13 101 13 [1,2,0,7,11,8,9,0,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170696 : Forces 13 101 12 [1,2,0,7,11,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258330⟩, True.intro⟩, step258331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258332 : Forces 13 101 13 [1,2,0,7,0,8,9,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350938 : Forces 13 101 14 [1,2,12,7,0,8,9,11,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step350939 : Forces 13 101 14 [1,2,12,7,13,8,9,11,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step350940 : Forces 13 101 14 [1,2,12,7,0,8,9,11,5,13,6,4] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step258333 : Forces 13 101 13 [1,2,12,7,0,8,9,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step350938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258334 : Forces 13 101 13 [1,2,0,7,12,8,9,11,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step258335 : Forces 13 101 13 [1,2,0,7,0,8,9,11,5,12,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step170697 : Forces 13 101 12 [1,2,0,7,0,8,9,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step258332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258333⟩, True.intro⟩, step258334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170698 : Forces 13 101 12 [1,2,0,7,0,8,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step105229 : Forces 13 101 11 [1,2,0,7,0,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170695⟩, True.intro⟩, step170696⟩, True.intro⟩, True.intro⟩, step170697⟩, True.intro⟩, step170698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54249 : Forces 13 101 10 [1,2,0,7,0,8,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105229
  decide +kernel

theorem step170699 : Forces 13 101 12 [1,2,0,7,0,8,0,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170700 : Forces 13 101 12 [1,2,11,7,0,8,0,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step258336 : Forces 13 101 13 [1,2,0,7,11,8,0,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258337 : Forces 13 101 13 [1,2,12,7,11,8,0,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258338 : Forces 13 101 13 [1,2,0,7,11,8,12,9,5,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step258339 : Forces 13 101 13 [1,2,0,7,11,8,0,9,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170701 : Forces 13 101 12 [1,2,0,7,11,8,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258338⟩, True.intro⟩, True.intro⟩, step258339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258340 : Forces 13 101 13 [1,2,0,7,0,8,11,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258341 : Forces 13 101 13 [1,2,12,7,0,8,11,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258342 : Forces 13 101 13 [1,2,0,7,12,8,11,9,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step258343 : Forces 13 101 13 [1,2,0,7,0,8,11,9,5,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step170702 : Forces 13 101 12 [1,2,0,7,0,8,11,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258341⟩, True.intro⟩, step258342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170703 : Forces 13 101 12 [1,2,0,7,0,8,0,9,5,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step105230 : Forces 13 101 11 [1,2,0,7,0,8,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170700⟩, True.intro⟩, step170701⟩, True.intro⟩, step170702⟩, True.intro⟩, True.intro⟩, step170703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54250 : Forces 13 101 10 [1,2,0,7,0,8,0,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105230
  decide +kernel

theorem step54251 : Forces 13 101 10 [1,2,0,7,0,8,0,0,5,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24212 : Forces 13 101 9 [1,2,0,7,0,8,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54247⟩, True.intro⟩, step54248⟩, True.intro⟩, step54249⟩, step54250⟩, True.intro⟩, step54251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54252 : Forces 13 101 10 [1,2,0,7,0,0,8,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54253 : Forces 13 101 10 [1,2,9,7,0,0,8,0,5,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step170704 : Forces 13 101 12 [1,2,0,7,9,0,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170705 : Forces 13 101 12 [1,2,11,7,9,0,8,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step258344 : Forces 13 101 13 [1,2,0,7,9,11,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258345 : Forces 13 101 13 [1,2,12,7,9,11,8,0,5,0,6,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step258346 : Forces 13 101 13 [1,2,0,7,9,11,8,12,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step258347 : Forces 13 101 13 [1,2,0,7,9,11,8,0,5,12,6,4] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step170706 : Forces 13 101 12 [1,2,0,7,9,11,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258346⟩, True.intro⟩, step258347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170707 : Forces 13 101 12 [1,2,0,7,9,0,8,11,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step170708 : Forces 13 101 12 [1,2,0,7,9,0,8,0,5,11,6,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step105231 : Forces 13 101 11 [1,2,0,7,9,0,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170705⟩, True.intro⟩, True.intro⟩, step170706⟩, True.intro⟩, step170707⟩, True.intro⟩, step170708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54254 : Forces 13 101 10 [1,2,0,7,9,0,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105231
  decide +kernel

theorem step170709 : Forces 13 101 12 [1,2,0,7,0,9,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step170710 : Forces 13 101 12 [1,2,11,7,0,9,8,0,5,0,6,4] [] Required := by
  refine priced 10002 [(1053,p 0xc98a495250712830f18a40a51852882942),(526,p 0x192d49264a0e21061a2948)] ?_
  decide +kernel

theorem step258348 : Forces 13 101 13 [1,2,0,7,11,9,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258349 : Forces 13 101 13 [1,2,12,7,11,9,8,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step258350 : Forces 13 101 13 [1,2,0,7,11,9,8,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step258351 : Forces 13 101 13 [1,2,0,7,11,9,8,0,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170711 : Forces 13 101 12 [1,2,0,7,11,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258350⟩, True.intro⟩, step258351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258352 : Forces 13 101 13 [1,2,0,7,0,9,8,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258353 : Forces 13 101 13 [1,2,12,7,0,9,8,11,5,0,6,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step258354 : Forces 13 101 13 [1,2,0,7,12,9,8,11,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step258355 : Forces 13 101 13 [1,2,0,7,0,9,8,11,5,12,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step170712 : Forces 13 101 12 [1,2,0,7,0,9,8,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step258352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258353⟩, True.intro⟩, step258354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170713 : Forces 13 101 12 [1,2,0,7,0,9,8,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step105232 : Forces 13 101 11 [1,2,0,7,0,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170710⟩, True.intro⟩, step170711⟩, True.intro⟩, True.intro⟩, step170712⟩, True.intro⟩, step170713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54255 : Forces 13 101 10 [1,2,0,7,0,9,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105232
  decide +kernel

theorem step170714 : Forces 13 101 12 [1,2,0,7,0,0,8,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170715 : Forces 13 101 12 [1,2,11,7,0,0,8,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step170716 : Forces 13 101 12 [1,2,0,7,11,0,8,9,5,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step258356 : Forces 13 101 13 [1,2,0,7,0,11,8,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258357 : Forces 13 101 13 [1,2,12,7,0,11,8,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step258358 : Forces 13 101 13 [1,2,0,7,12,11,8,9,5,0,6,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step258359 : Forces 13 101 13 [1,2,0,7,0,11,8,9,5,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170717 : Forces 13 101 12 [1,2,0,7,0,11,8,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258357⟩, True.intro⟩, step258358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170718 : Forces 13 101 12 [1,2,0,7,0,0,8,9,5,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step105233 : Forces 13 101 11 [1,2,0,7,0,0,8,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170715⟩, True.intro⟩, step170716⟩, step170717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54256 : Forces 13 101 10 [1,2,0,7,0,0,8,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105233
  decide +kernel

theorem step54257 : Forces 13 101 10 [1,2,0,7,0,0,8,0,5,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24213 : Forces 13 101 9 [1,2,0,7,0,0,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54253⟩, True.intro⟩, step54254⟩, step54255⟩, True.intro⟩, step54256⟩, True.intro⟩, step54257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54258 : Forces 13 101 10 [1,2,0,7,0,0,0,8,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step54259 : Forces 13 101 10 [1,2,9,7,0,0,0,8,5,0,6,4] [] Required := by
  refine priced 9999 [(251,p 0x19314918a4154d118a40c51862882942),(171,p 0x19314918a4134d118a40c51862882942),(251,p 0x19314914a41344f14a40a51852882942),(164,p 0x64c5249a278a520528c2944),(178,p 0x1929492689e2948),(105,p 0x1929492289a2948),(171,p 0x64a5248a2314a),(181,p 0x64a52489e314a),(105,p 0xc52889e314a),(177,p 0xb52889e314a),(321,p 0x79a294a)] ?_
  decide +kernel

theorem step54260 : Forces 13 101 10 [1,2,0,7,9,0,0,8,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step170719 : Forces 13 101 12 [1,2,0,7,0,9,0,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170720 : Forces 13 101 12 [1,2,11,7,0,9,0,8,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step258360 : Forces 13 101 13 [1,2,0,7,11,9,0,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step258361 : Forces 13 101 13 [1,2,12,7,11,9,0,8,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step258362 : Forces 13 101 13 [1,2,0,7,11,9,12,8,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step258363 : Forces 13 101 13 [1,2,0,7,11,9,0,8,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step170721 : Forces 13 101 12 [1,2,0,7,11,9,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258362⟩, True.intro⟩, True.intro⟩, step258363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258364 : Forces 13 101 13 [1,2,0,7,0,9,11,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258365 : Forces 13 101 13 [1,2,12,7,0,9,11,8,5,0,6,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step258366 : Forces 13 101 13 [1,2,0,7,12,9,11,8,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step258367 : Forces 13 101 13 [1,2,0,7,0,9,11,8,5,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step170722 : Forces 13 101 12 [1,2,0,7,0,9,11,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258365⟩, True.intro⟩, step258366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170723 : Forces 13 101 12 [1,2,0,7,0,9,0,8,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105234 : Forces 13 101 11 [1,2,0,7,0,9,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step170719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170720⟩, True.intro⟩, step170721⟩, True.intro⟩, step170722⟩, True.intro⟩, True.intro⟩, step170723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54261 : Forces 13 101 10 [1,2,0,7,0,9,0,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105234
  decide +kernel

theorem step170724 : Forces 13 101 12 [1,2,0,7,0,0,9,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170725 : Forces 13 101 12 [1,2,11,7,0,0,9,8,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step170726 : Forces 13 101 12 [1,2,0,7,11,0,9,8,5,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step258368 : Forces 13 101 13 [1,2,0,7,0,11,9,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258369 : Forces 13 101 13 [1,2,12,7,0,11,9,8,5,0,6,4] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step404831 : Forces 13 101 15 [1,2,0,7,12,11,9,8,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404832 : Forces 13 101 15 [1,2,14,7,12,11,9,8,5,0,6,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step404833 : Forces 13 101 15 [1,2,0,7,12,11,9,8,5,14,6,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step350941 : Forces 13 101 14 [1,2,0,7,12,11,9,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step404831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258370 : Forces 13 101 13 [1,2,0,7,12,11,9,8,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step350941
  decide +kernel

theorem step258371 : Forces 13 101 13 [1,2,0,7,0,11,9,8,5,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step170727 : Forces 13 101 12 [1,2,0,7,0,11,9,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258369⟩, True.intro⟩, step258370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170728 : Forces 13 101 12 [1,2,0,7,0,0,9,8,5,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step105235 : Forces 13 101 11 [1,2,0,7,0,0,9,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step170724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170725⟩, True.intro⟩, step170726⟩, step170727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54262 : Forces 13 101 10 [1,2,0,7,0,0,9,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105235
  decide +kernel

theorem step54263 : Forces 13 101 10 [1,2,0,7,0,0,0,8,5,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24214 : Forces 13 101 9 [1,2,0,7,0,0,0,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step54258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54259⟩, True.intro⟩, step54260⟩, step54261⟩, step54262⟩, True.intro⟩, True.intro⟩, step54263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24215 : Forces 13 101 9 [1,2,0,7,0,0,0,0,5,8,6,4] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10983 : Forces 13 101 8 [1,2,0,7,0,0,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step24209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24210⟩, True.intro⟩, step24211⟩, step24212⟩, step24213⟩, step24214⟩, True.intro⟩, step24215⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

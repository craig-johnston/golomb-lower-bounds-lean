import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32414 : Forces 13 101 9 [1,3,0,0,0,5,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step126050 : Forces 13 101 11 [1,3,8,0,0,5,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step126051 : Forces 13 101 11 [1,3,8,10,0,5,0,0,6,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step126052 : Forces 13 101 11 [1,3,8,0,10,5,0,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step126053 : Forces 13 101 11 [1,3,8,0,0,5,10,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step126054 : Forces 13 101 11 [1,3,8,0,0,5,0,10,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step126055 : Forces 13 101 11 [1,3,8,0,0,5,0,0,6,10,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x5511ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step69190 : Forces 13 101 10 [1,3,8,0,0,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step126050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126051⟩, step126052⟩, True.intro⟩, step126053⟩, step126054⟩, True.intro⟩, step126055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32415 : Forces 13 101 9 [1,3,8,0,0,5,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69190
  decide +kernel

theorem step126056 : Forces 13 101 11 [1,3,0,8,0,5,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200005 : Forces 13 101 12 [1,3,10,8,0,5,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step200006 : Forces 13 101 12 [1,3,10,8,11,5,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step290189 : Forces 13 101 13 [1,3,10,8,0,5,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step290190 : Forces 13 101 13 [1,3,10,8,12,5,11,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step290191 : Forces 13 101 13 [1,3,10,8,0,5,11,12,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step290192 : Forces 13 101 13 [1,3,10,8,0,5,11,0,6,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step200007 : Forces 13 101 12 [1,3,10,8,0,5,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step290189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290190⟩, True.intro⟩, True.intro⟩, step290191⟩, True.intro⟩, step290192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290193 : Forces 13 101 13 [1,3,10,8,0,5,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step290194 : Forces 13 101 13 [1,3,10,8,12,5,0,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290195 : Forces 13 101 13 [1,3,10,8,0,5,12,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step290196 : Forces 13 101 13 [1,3,10,8,0,5,0,11,6,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step200008 : Forces 13 101 12 [1,3,10,8,0,5,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step290193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290194⟩, True.intro⟩, step290195⟩, True.intro⟩, True.intro⟩, step290196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200009 : Forces 13 101 12 [1,3,10,8,0,5,0,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step126057 : Forces 13 101 11 [1,3,10,8,0,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step200005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200006⟩, True.intro⟩, step200007⟩, step200008⟩, True.intro⟩, step200009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200010 : Forces 13 101 12 [1,3,0,8,10,5,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step200011 : Forces 13 101 12 [1,3,11,8,10,5,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step290197 : Forces 13 101 13 [1,3,0,8,10,5,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290198 : Forces 13 101 13 [1,3,12,8,10,5,11,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290199 : Forces 13 101 13 [1,3,0,8,10,5,11,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step290200 : Forces 13 101 13 [1,3,0,8,10,5,11,0,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step200012 : Forces 13 101 12 [1,3,0,8,10,5,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step290197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290199⟩, True.intro⟩, step290200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290201 : Forces 13 101 13 [1,3,0,8,10,5,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290202 : Forces 13 101 13 [1,3,12,8,10,5,0,11,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290203 : Forces 13 101 13 [1,3,0,8,10,5,12,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step290204 : Forces 13 101 13 [1,3,0,8,10,5,0,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step200013 : Forces 13 101 12 [1,3,0,8,10,5,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step290201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290203⟩, True.intro⟩, True.intro⟩, step290204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200014 : Forces 13 101 12 [1,3,0,8,10,5,0,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step126058 : Forces 13 101 11 [1,3,0,8,10,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step200010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200012⟩, step200013⟩, True.intro⟩, step200014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200015 : Forces 13 101 12 [1,3,0,8,0,5,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step200016 : Forces 13 101 12 [1,3,11,8,0,5,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290205 : Forces 13 101 13 [1,3,0,8,11,5,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290206 : Forces 13 101 13 [1,3,12,8,11,5,10,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step369545 : Forces 13 101 14 [1,3,0,8,11,5,10,12,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369546 : Forces 13 101 14 [1,3,13,8,11,5,10,12,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step369547 : Forces 13 101 14 [1,3,0,8,11,5,10,12,6,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step290207 : Forces 13 101 13 [1,3,0,8,11,5,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step369545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290208 : Forces 13 101 13 [1,3,0,8,11,5,10,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step200017 : Forces 13 101 12 [1,3,0,8,11,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step290205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290207⟩, True.intro⟩, step290208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290209 : Forces 13 101 13 [1,3,0,8,0,5,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290210 : Forces 13 101 13 [1,3,12,8,0,5,10,11,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step290211 : Forces 13 101 13 [1,3,0,8,12,5,10,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290212 : Forces 13 101 13 [1,3,0,8,0,5,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step200018 : Forces 13 101 12 [1,3,0,8,0,5,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step290209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290210⟩, True.intro⟩, step290211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290213 : Forces 13 101 13 [1,3,0,8,0,5,10,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290214 : Forces 13 101 13 [1,3,12,8,0,5,10,0,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step290215 : Forces 13 101 13 [1,3,0,8,12,5,10,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step290216 : Forces 13 101 13 [1,3,0,8,0,5,10,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200019 : Forces 13 101 12 [1,3,0,8,0,5,10,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step290213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290214⟩, True.intro⟩, step290215⟩, True.intro⟩, True.intro⟩, step290216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126059 : Forces 13 101 11 [1,3,0,8,0,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step200015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200016⟩, True.intro⟩, step200017⟩, True.intro⟩, True.intro⟩, step200018⟩, True.intro⟩, step200019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200020 : Forces 13 101 12 [1,3,0,8,0,5,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290217 : Forces 13 101 13 [1,3,11,8,0,5,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step290218 : Forces 13 101 13 [1,3,11,8,12,5,0,10,6,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step290219 : Forces 13 101 13 [1,3,11,8,0,5,12,10,6,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step290220 : Forces 13 101 13 [1,3,11,8,0,5,0,10,6,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step200021 : Forces 13 101 12 [1,3,11,8,0,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step290217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290218⟩, True.intro⟩, step290219⟩, True.intro⟩, True.intro⟩, step290220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200022 : Forces 13 101 12 [1,3,0,8,11,5,0,10,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step200023 : Forces 13 101 12 [1,3,0,8,0,5,11,10,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step290221 : Forces 13 101 13 [1,3,0,8,0,5,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290222 : Forces 13 101 13 [1,3,12,8,0,5,0,10,6,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step290223 : Forces 13 101 13 [1,3,0,8,12,5,0,10,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step290224 : Forces 13 101 13 [1,3,0,8,0,5,12,10,6,11,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step200024 : Forces 13 101 12 [1,3,0,8,0,5,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step290221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290222⟩, True.intro⟩, step290223⟩, True.intro⟩, step290224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126060 : Forces 13 101 11 [1,3,0,8,0,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step200020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200021⟩, True.intro⟩, step200022⟩, True.intro⟩, step200023⟩, True.intro⟩, True.intro⟩, step200024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200025 : Forces 13 101 12 [1,3,0,8,0,5,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200026 : Forces 13 101 12 [1,3,11,8,0,5,0,0,6,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step200027 : Forces 13 101 12 [1,3,0,8,11,5,0,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step200028 : Forces 13 101 12 [1,3,0,8,0,5,11,0,6,10,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step200029 : Forces 13 101 12 [1,3,0,8,0,5,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126061 : Forces 13 101 11 [1,3,0,8,0,5,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step200025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200026⟩, True.intro⟩, step200027⟩, True.intro⟩, step200028⟩, step200029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69191 : Forces 13 101 10 [1,3,0,8,0,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step126056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126057⟩, True.intro⟩, step126058⟩, True.intro⟩, step126059⟩, step126060⟩, True.intro⟩, step126061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32416 : Forces 13 101 9 [1,3,0,8,0,5,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69191
  decide +kernel

theorem step126062 : Forces 13 101 11 [1,3,0,0,8,5,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step126063 : Forces 13 101 11 [1,3,10,0,8,5,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step200030 : Forces 13 101 12 [1,3,0,10,8,5,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step200031 : Forces 13 101 12 [1,3,11,10,8,5,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step290225 : Forces 13 101 13 [1,3,0,10,8,5,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290226 : Forces 13 101 13 [1,3,12,10,8,5,11,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step290227 : Forces 13 101 13 [1,3,0,10,8,5,11,12,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step290228 : Forces 13 101 13 [1,3,0,10,8,5,11,0,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step200032 : Forces 13 101 12 [1,3,0,10,8,5,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step290225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290227⟩, True.intro⟩, step290228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290229 : Forces 13 101 13 [1,3,0,10,8,5,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290230 : Forces 13 101 13 [1,3,12,10,8,5,0,11,6,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step290231 : Forces 13 101 13 [1,3,0,10,8,5,12,11,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step290232 : Forces 13 101 13 [1,3,0,10,8,5,0,11,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step200033 : Forces 13 101 12 [1,3,0,10,8,5,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step290229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290231⟩, True.intro⟩, True.intro⟩, step290232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200034 : Forces 13 101 12 [1,3,0,10,8,5,0,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step126064 : Forces 13 101 11 [1,3,0,10,8,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step200030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200032⟩, step200033⟩, True.intro⟩, step200034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200035 : Forces 13 101 12 [1,3,0,0,8,5,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step200036 : Forces 13 101 12 [1,3,11,0,8,5,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step290233 : Forces 13 101 13 [1,3,0,11,8,5,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290234 : Forces 13 101 13 [1,3,12,11,8,5,10,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step414399 : Forces 13 101 15 [1,3,0,11,8,5,10,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414400 : Forces 13 101 15 [1,3,14,11,8,5,10,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step414401 : Forces 13 101 15 [1,3,0,11,8,5,10,12,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step369548 : Forces 13 101 14 [1,3,0,11,8,5,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step414399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290235 : Forces 13 101 13 [1,3,0,11,8,5,10,12,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step369548
  decide +kernel

theorem step290236 : Forces 13 101 13 [1,3,0,11,8,5,10,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step200037 : Forces 13 101 12 [1,3,0,11,8,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step290233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290235⟩, True.intro⟩, step290236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290237 : Forces 13 101 13 [1,3,0,0,8,5,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290238 : Forces 13 101 13 [1,3,12,0,8,5,10,11,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step414402 : Forces 13 101 15 [1,3,0,12,8,5,10,11,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414403 : Forces 13 101 15 [1,3,14,12,8,5,10,11,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step414404 : Forces 13 101 15 [1,3,0,12,8,5,10,11,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step369549 : Forces 13 101 14 [1,3,0,12,8,5,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step414402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290239 : Forces 13 101 13 [1,3,0,12,8,5,10,11,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step369549
  decide +kernel

theorem step290240 : Forces 13 101 13 [1,3,0,0,8,5,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step200038 : Forces 13 101 12 [1,3,0,0,8,5,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step290237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290238⟩, step290239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290241 : Forces 13 101 13 [1,3,0,0,8,5,10,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step290242 : Forces 13 101 13 [1,3,12,0,8,5,10,0,6,11,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step290243 : Forces 13 101 13 [1,3,0,12,8,5,10,0,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step290244 : Forces 13 101 13 [1,3,0,0,8,5,10,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step200039 : Forces 13 101 12 [1,3,0,0,8,5,10,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step290241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290242⟩, step290243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126065 : Forces 13 101 11 [1,3,0,0,8,5,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step200035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200036⟩, step200037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200038⟩, True.intro⟩, step200039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200040 : Forces 13 101 12 [1,3,0,0,8,5,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step290245 : Forces 13 101 13 [1,3,11,0,8,5,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step290246 : Forces 13 101 13 [1,3,11,12,8,5,0,10,6,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step290247 : Forces 13 101 13 [1,3,11,0,8,5,12,10,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step290248 : Forces 13 101 13 [1,3,11,0,8,5,0,10,6,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step200041 : Forces 13 101 12 [1,3,11,0,8,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step290245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290246⟩, True.intro⟩, True.intro⟩, step290247⟩, True.intro⟩, True.intro⟩, step290248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290249 : Forces 13 101 13 [1,3,0,11,8,5,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290250 : Forces 13 101 13 [1,3,12,11,8,5,0,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step414405 : Forces 13 101 15 [1,3,0,11,8,5,12,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414406 : Forces 13 101 15 [1,3,14,11,8,5,12,10,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step414407 : Forces 13 101 15 [1,3,0,11,8,5,12,10,6,14,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step369550 : Forces 13 101 14 [1,3,0,11,8,5,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step414405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290251 : Forces 13 101 13 [1,3,0,11,8,5,12,10,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step369550
  decide +kernel

theorem step290252 : Forces 13 101 13 [1,3,0,11,8,5,0,10,6,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step200042 : Forces 13 101 12 [1,3,0,11,8,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step290249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290251⟩, True.intro⟩, True.intro⟩, step290252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200043 : Forces 13 101 12 [1,3,0,0,8,5,11,10,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step290253 : Forces 13 101 13 [1,3,0,0,8,5,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step290254 : Forces 13 101 13 [1,3,12,0,8,5,0,10,6,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step290255 : Forces 13 101 13 [1,3,0,12,8,5,0,10,6,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step290256 : Forces 13 101 13 [1,3,0,0,8,5,12,10,6,11,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step200044 : Forces 13 101 12 [1,3,0,0,8,5,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step290253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290254⟩, step290255⟩, True.intro⟩, True.intro⟩, step290256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126066 : Forces 13 101 11 [1,3,0,0,8,5,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step200040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200041⟩, step200042⟩, True.intro⟩, True.intro⟩, step200043⟩, True.intro⟩, True.intro⟩, step200044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200045 : Forces 13 101 12 [1,3,0,0,8,5,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step200046 : Forces 13 101 12 [1,3,11,0,8,5,0,0,6,10,7,2] [] Required := by
  refine priced 9998 [(714,p 0x2a990730739468c41852082902),(2857,p 0x133c73982108)] ?_
  decide +kernel

theorem step200047 : Forces 13 101 12 [1,3,0,11,8,5,0,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step200048 : Forces 13 101 12 [1,3,0,0,8,5,11,0,6,10,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step200049 : Forces 13 101 12 [1,3,0,0,8,5,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step126067 : Forces 13 101 11 [1,3,0,0,8,5,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step200045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200046⟩, step200047⟩, True.intro⟩, True.intro⟩, step200048⟩, step200049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69192 : Forces 13 101 10 [1,3,0,0,8,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step126062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126063⟩, step126064⟩, True.intro⟩, True.intro⟩, step126065⟩, step126066⟩, True.intro⟩, step126067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32417 : Forces 13 101 9 [1,3,0,0,8,5,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69192
  decide +kernel

theorem step126068 : Forces 13 101 11 [1,3,0,0,0,5,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step126069 : Forces 13 101 11 [1,3,10,0,0,5,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step200050 : Forces 13 101 12 [1,3,0,10,0,5,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step290257 : Forces 13 101 13 [1,3,11,10,0,5,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step290258 : Forces 13 101 13 [1,3,11,10,12,5,8,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step290259 : Forces 13 101 13 [1,3,11,10,0,5,8,12,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step290260 : Forces 13 101 13 [1,3,11,10,0,5,8,0,6,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step200051 : Forces 13 101 12 [1,3,11,10,0,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step290257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290258⟩, True.intro⟩, True.intro⟩, step290259⟩, True.intro⟩, step290260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290261 : Forces 13 101 13 [1,3,0,10,11,5,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290262 : Forces 13 101 13 [1,3,12,10,11,5,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step290263 : Forces 13 101 13 [1,3,0,10,11,5,8,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step290264 : Forces 13 101 13 [1,3,0,10,11,5,8,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step200052 : Forces 13 101 12 [1,3,0,10,11,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step290261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290263⟩, True.intro⟩, step290264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290265 : Forces 13 101 13 [1,3,0,10,0,5,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290266 : Forces 13 101 13 [1,3,12,10,0,5,8,11,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step290267 : Forces 13 101 13 [1,3,0,10,12,5,8,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290268 : Forces 13 101 13 [1,3,0,10,0,5,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step200053 : Forces 13 101 12 [1,3,0,10,0,5,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step290265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290266⟩, True.intro⟩, step290267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290269 : Forces 13 101 13 [1,3,0,10,0,5,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290270 : Forces 13 101 13 [1,3,12,10,0,5,8,0,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step290271 : Forces 13 101 13 [1,3,0,10,12,5,8,0,6,11,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step290272 : Forces 13 101 13 [1,3,0,10,0,5,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step200054 : Forces 13 101 12 [1,3,0,10,0,5,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step290269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290270⟩, True.intro⟩, step290271⟩, True.intro⟩, True.intro⟩, step290272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126070 : Forces 13 101 11 [1,3,0,10,0,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step200050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200051⟩, True.intro⟩, step200052⟩, True.intro⟩, True.intro⟩, step200053⟩, True.intro⟩, step200054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200055 : Forces 13 101 12 [1,3,0,0,10,5,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step200056 : Forces 13 101 12 [1,3,11,0,10,5,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step290273 : Forces 13 101 13 [1,3,0,11,10,5,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290274 : Forces 13 101 13 [1,3,12,11,10,5,8,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step290275 : Forces 13 101 13 [1,3,0,11,10,5,8,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step290276 : Forces 13 101 13 [1,3,0,11,10,5,8,0,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step200057 : Forces 13 101 12 [1,3,0,11,10,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step290273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290275⟩, True.intro⟩, step290276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290277 : Forces 13 101 13 [1,3,0,0,10,5,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290278 : Forces 13 101 13 [1,3,12,0,10,5,8,11,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step414408 : Forces 13 101 15 [1,3,0,12,10,5,8,11,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414409 : Forces 13 101 15 [1,3,14,12,10,5,8,11,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step414410 : Forces 13 101 15 [1,3,0,12,10,5,8,11,6,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step369551 : Forces 13 101 14 [1,3,0,12,10,5,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step414408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290279 : Forces 13 101 13 [1,3,0,12,10,5,8,11,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step369551
  decide +kernel

theorem step290280 : Forces 13 101 13 [1,3,0,0,10,5,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step200058 : Forces 13 101 12 [1,3,0,0,10,5,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step290277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290278⟩, step290279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290281 : Forces 13 101 13 [1,3,0,0,10,5,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step290282 : Forces 13 101 13 [1,3,12,0,10,5,8,0,6,11,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step414411 : Forces 13 101 15 [1,3,0,12,10,5,8,0,6,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step414412 : Forces 13 101 15 [1,3,14,12,10,5,8,0,6,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step414413 : Forces 13 101 15 [1,3,0,12,10,5,8,14,6,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step369552 : Forces 13 101 14 [1,3,0,12,10,5,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step414411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290283 : Forces 13 101 13 [1,3,0,12,10,5,8,0,6,11,7,2] [] Required := by
  refine advance 5 7 ?_ step369552
  decide +kernel

theorem step290284 : Forces 13 101 13 [1,3,0,0,10,5,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step200059 : Forces 13 101 12 [1,3,0,0,10,5,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step290281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290282⟩, step290283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126071 : Forces 13 101 11 [1,3,0,0,10,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step200055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200056⟩, step200057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200058⟩, True.intro⟩, step200059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200060 : Forces 13 101 12 [1,3,0,0,0,5,8,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step200061 : Forces 13 101 12 [1,3,11,0,0,5,8,10,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step290285 : Forces 13 101 13 [1,3,0,11,0,5,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290286 : Forces 13 101 13 [1,3,12,11,0,5,8,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step290287 : Forces 13 101 13 [1,3,0,11,12,5,8,10,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step290288 : Forces 13 101 13 [1,3,0,11,0,5,8,10,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step200062 : Forces 13 101 12 [1,3,0,11,0,5,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step290285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290286⟩, True.intro⟩, step290287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200063 : Forces 13 101 12 [1,3,0,0,11,5,8,10,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step200064 : Forces 13 101 12 [1,3,0,0,0,5,8,10,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step126072 : Forces 13 101 11 [1,3,0,0,0,5,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step200060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200061⟩, step200062⟩, step200063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200065 : Forces 13 101 12 [1,3,0,0,0,5,8,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step200066 : Forces 13 101 12 [1,3,11,0,0,5,8,0,6,10,7,2] [] Required := by
  refine priced 10000 [(385,p 0x2a4a0e25061e68841842082102),(769,p 0x264a0e21061e68841842082102),(384,p 0x264a0e21061e48841842082102),(1539,p 0x21081a2108)] ?_
  decide +kernel

theorem step290289 : Forces 13 101 13 [1,3,0,11,0,5,8,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290290 : Forces 13 101 13 [1,3,12,11,0,5,8,0,6,10,7,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step290291 : Forces 13 101 13 [1,3,0,11,12,5,8,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step290292 : Forces 13 101 13 [1,3,0,11,0,5,8,12,6,10,7,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step200067 : Forces 13 101 12 [1,3,0,11,0,5,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step290289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290290⟩, True.intro⟩, step290291⟩, True.intro⟩, True.intro⟩, step290292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200068 : Forces 13 101 12 [1,3,0,0,11,5,8,0,6,10,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step200069 : Forces 13 101 12 [1,3,0,0,0,5,8,11,6,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step126073 : Forces 13 101 11 [1,3,0,0,0,5,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step200065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200066⟩, step200067⟩, step200068⟩, True.intro⟩, True.intro⟩, step200069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69193 : Forces 13 101 10 [1,3,0,0,0,5,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step126068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126069⟩, step126070⟩, step126071⟩, True.intro⟩, True.intro⟩, step126072⟩, True.intro⟩, step126073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32418 : Forces 13 101 9 [1,3,0,0,0,5,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69193
  decide +kernel

theorem step126074 : Forces 13 101 11 [1,3,0,0,0,5,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step126075 : Forces 13 101 11 [1,3,10,0,0,5,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step200070 : Forces 13 101 12 [1,3,0,10,0,5,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200071 : Forces 13 101 12 [1,3,11,10,0,5,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step290293 : Forces 13 101 13 [1,3,0,10,11,5,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290294 : Forces 13 101 13 [1,3,12,10,11,5,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step290295 : Forces 13 101 13 [1,3,0,10,11,5,12,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step290296 : Forces 13 101 13 [1,3,0,10,11,5,0,8,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step200072 : Forces 13 101 12 [1,3,0,10,11,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step290293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290295⟩, True.intro⟩, True.intro⟩, step290296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290297 : Forces 13 101 13 [1,3,0,10,0,5,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290298 : Forces 13 101 13 [1,3,12,10,0,5,11,8,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step369553 : Forces 13 101 14 [1,3,0,10,12,5,11,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369554 : Forces 13 101 14 [1,3,13,10,12,5,11,8,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step369555 : Forces 13 101 14 [1,3,0,10,12,5,11,8,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step290299 : Forces 13 101 13 [1,3,0,10,12,5,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step369553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290300 : Forces 13 101 13 [1,3,0,10,0,5,11,8,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step200073 : Forces 13 101 12 [1,3,0,10,0,5,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step290297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290298⟩, True.intro⟩, step290299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200074 : Forces 13 101 12 [1,3,0,10,0,5,0,8,6,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step126076 : Forces 13 101 11 [1,3,0,10,0,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step200070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200071⟩, True.intro⟩, step200072⟩, True.intro⟩, step200073⟩, True.intro⟩, True.intro⟩, step200074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200075 : Forces 13 101 12 [1,3,0,0,10,5,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step200076 : Forces 13 101 12 [1,3,11,0,10,5,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step290301 : Forces 13 101 13 [1,3,0,11,10,5,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290302 : Forces 13 101 13 [1,3,12,11,10,5,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290303 : Forces 13 101 13 [1,3,0,11,10,5,12,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step290304 : Forces 13 101 13 [1,3,0,11,10,5,0,8,6,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step200077 : Forces 13 101 12 [1,3,0,11,10,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step290301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290303⟩, True.intro⟩, True.intro⟩, step290304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290305 : Forces 13 101 13 [1,3,0,0,10,5,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290306 : Forces 13 101 13 [1,3,12,0,10,5,11,8,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step369556 : Forces 13 101 14 [1,3,0,12,10,5,11,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369557 : Forces 13 101 14 [1,3,13,12,10,5,11,8,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step369558 : Forces 13 101 14 [1,3,0,12,10,5,11,8,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step290307 : Forces 13 101 13 [1,3,0,12,10,5,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step369556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290308 : Forces 13 101 13 [1,3,0,0,10,5,11,8,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step200078 : Forces 13 101 12 [1,3,0,0,10,5,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step290305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290306⟩, step290307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290309 : Forces 13 101 13 [1,3,0,0,10,5,0,8,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step290310 : Forces 13 101 13 [1,3,12,0,10,5,0,8,6,11,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step369559 : Forces 13 101 14 [1,3,0,12,10,5,0,8,6,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369560 : Forces 13 101 14 [1,3,13,12,10,5,0,8,6,11,7,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step369561 : Forces 13 101 14 [1,3,0,12,10,5,13,8,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step290311 : Forces 13 101 13 [1,3,0,12,10,5,0,8,6,11,7,2] [] Required := by
  refine splitGap ?_ step369559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290312 : Forces 13 101 13 [1,3,0,0,10,5,12,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step200079 : Forces 13 101 12 [1,3,0,0,10,5,0,8,6,11,7,2] [] Required := by
  refine splitGap ?_ step290309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290310⟩, step290311⟩, True.intro⟩, True.intro⟩, step290312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126077 : Forces 13 101 11 [1,3,0,0,10,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step200075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200076⟩, step200077⟩, True.intro⟩, True.intro⟩, step200078⟩, True.intro⟩, True.intro⟩, step200079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200080 : Forces 13 101 12 [1,3,0,0,0,5,10,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step200081 : Forces 13 101 12 [1,3,11,0,0,5,10,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step290313 : Forces 13 101 13 [1,3,0,11,0,5,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290314 : Forces 13 101 13 [1,3,12,11,0,5,10,8,6,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step290315 : Forces 13 101 13 [1,3,0,11,12,5,10,8,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step290316 : Forces 13 101 13 [1,3,0,11,0,5,10,8,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step200082 : Forces 13 101 12 [1,3,0,11,0,5,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step290313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290314⟩, True.intro⟩, step290315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290317 : Forces 13 101 13 [1,3,0,0,11,5,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step290318 : Forces 13 101 13 [1,3,12,0,11,5,10,8,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step290319 : Forces 13 101 13 [1,3,0,12,11,5,10,8,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step290320 : Forces 13 101 13 [1,3,0,0,11,5,10,8,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step200083 : Forces 13 101 12 [1,3,0,0,11,5,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step290317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290318⟩, step290319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200084 : Forces 13 101 12 [1,3,0,0,0,5,10,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step126078 : Forces 13 101 11 [1,3,0,0,0,5,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step200080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200081⟩, step200082⟩, step200083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126079 : Forces 13 101 11 [1,3,0,0,0,5,0,8,6,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step69194 : Forces 13 101 10 [1,3,0,0,0,5,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step126074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126075⟩, step126076⟩, step126077⟩, True.intro⟩, step126078⟩, True.intro⟩, True.intro⟩, step126079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32419 : Forces 13 101 9 [1,3,0,0,0,5,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69194
  decide +kernel

theorem step126080 : Forces 13 101 11 [1,3,0,0,0,5,0,0,6,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step126081 : Forces 13 101 11 [1,3,10,0,0,5,0,0,6,8,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step200085 : Forces 13 101 12 [1,3,0,10,0,5,0,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200086 : Forces 13 101 12 [1,3,11,10,0,5,0,0,6,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step200087 : Forces 13 101 12 [1,3,0,10,11,5,0,0,6,8,7,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step290321 : Forces 13 101 13 [1,3,0,10,0,5,11,0,6,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290322 : Forces 13 101 13 [1,3,12,10,0,5,11,0,6,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290323 : Forces 13 101 13 [1,3,0,10,12,5,11,0,6,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290324 : Forces 13 101 13 [1,3,0,10,0,5,11,12,6,8,7,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step200088 : Forces 13 101 12 [1,3,0,10,0,5,11,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step290321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290322⟩, True.intro⟩, step290323⟩, True.intro⟩, True.intro⟩, step290324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200089 : Forces 13 101 12 [1,3,0,10,0,5,0,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step126082 : Forces 13 101 11 [1,3,0,10,0,5,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step200085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200086⟩, True.intro⟩, step200087⟩, True.intro⟩, step200088⟩, step200089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126083 : Forces 13 101 11 [1,3,0,0,10,5,0,0,6,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step126084 : Forces 13 101 11 [1,3,0,0,0,5,10,0,6,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step126085 : Forces 13 101 11 [1,3,0,0,0,5,0,10,6,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69195 : Forces 13 101 10 [1,3,0,0,0,5,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step126080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126081⟩, step126082⟩, step126083⟩, True.intro⟩, step126084⟩, step126085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32420 : Forces 13 101 9 [1,3,0,0,0,5,0,0,6,8,7,2] [] Required := by
  refine advance 10 12 ?_ step69195
  decide +kernel

theorem step14490 : Forces 13 101 8 [1,3,0,0,0,5,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step32414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32415⟩, step32416⟩, step32417⟩, True.intro⟩, step32418⟩, step32419⟩, True.intro⟩, step32420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14491 : Forces 13 101 8 [1,3,0,0,0,5,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101

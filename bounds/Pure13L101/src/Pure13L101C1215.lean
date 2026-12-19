import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step138165 : Forces 13 101 11 [1,4,9,0,0,3,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step215201 : Forces 13 101 12 [1,4,9,10,0,3,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step215202 : Forces 13 101 12 [1,4,9,10,11,3,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215203 : Forces 13 101 12 [1,4,9,10,0,3,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step308005 : Forces 13 101 13 [1,4,9,10,0,3,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308006 : Forces 13 101 13 [1,4,9,10,12,3,0,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step308007 : Forces 13 101 13 [1,4,9,10,0,3,12,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step308008 : Forces 13 101 13 [1,4,9,10,0,3,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step215204 : Forces 13 101 12 [1,4,9,10,0,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step308005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308006⟩, True.intro⟩, step308007⟩, True.intro⟩, True.intro⟩, step308008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215205 : Forces 13 101 12 [1,4,9,10,0,3,0,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step138166 : Forces 13 101 11 [1,4,9,10,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215202⟩, True.intro⟩, step215203⟩, step215204⟩, True.intro⟩, step215205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138167 : Forces 13 101 11 [1,4,9,0,10,3,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step138168 : Forces 13 101 11 [1,4,9,0,0,3,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step215206 : Forces 13 101 12 [1,4,9,0,0,3,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step308009 : Forces 13 101 13 [1,4,9,11,0,3,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308010 : Forces 13 101 13 [1,4,9,11,12,3,0,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step308011 : Forces 13 101 13 [1,4,9,11,0,3,12,10,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step308012 : Forces 13 101 13 [1,4,9,11,0,3,0,10,7,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step215207 : Forces 13 101 12 [1,4,9,11,0,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step308009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308010⟩, True.intro⟩, step308011⟩, True.intro⟩, True.intro⟩, step308012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215208 : Forces 13 101 12 [1,4,9,0,11,3,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215209 : Forces 13 101 12 [1,4,9,0,0,3,11,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step215210 : Forces 13 101 12 [1,4,9,0,0,3,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step138169 : Forces 13 101 11 [1,4,9,0,0,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step215206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215207⟩, step215208⟩, True.intro⟩, step215209⟩, True.intro⟩, True.intro⟩, step215210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138170 : Forces 13 101 11 [1,4,9,0,0,3,0,0,7,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x133c73986922106)] ?_
  decide +kernel

theorem step77881 : Forces 13 101 10 [1,4,9,0,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step138165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138166⟩, step138167⟩, True.intro⟩, step138168⟩, step138169⟩, True.intro⟩, step138170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138171 : Forces 13 101 11 [1,4,0,9,0,3,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215211 : Forces 13 101 12 [1,4,10,9,0,3,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step215212 : Forces 13 101 12 [1,4,10,9,11,3,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step215213 : Forces 13 101 12 [1,4,10,9,0,3,11,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step308013 : Forces 13 101 13 [1,4,10,9,0,3,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308014 : Forces 13 101 13 [1,4,10,9,12,3,0,11,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step308015 : Forces 13 101 13 [1,4,10,9,0,3,12,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step308016 : Forces 13 101 13 [1,4,10,9,0,3,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step215214 : Forces 13 101 12 [1,4,10,9,0,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step308013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308014⟩, True.intro⟩, step308015⟩, True.intro⟩, True.intro⟩, step308016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215215 : Forces 13 101 12 [1,4,10,9,0,3,0,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step138172 : Forces 13 101 11 [1,4,10,9,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215212⟩, True.intro⟩, step215213⟩, step215214⟩, True.intro⟩, step215215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215216 : Forces 13 101 12 [1,4,0,9,10,3,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step215217 : Forces 13 101 12 [1,4,11,9,10,3,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step308017 : Forces 13 101 13 [1,4,0,9,10,3,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step308018 : Forces 13 101 13 [1,4,12,9,10,3,11,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step308019 : Forces 13 101 13 [1,4,0,9,10,3,11,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step308020 : Forces 13 101 13 [1,4,0,9,10,3,11,0,7,12,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step215218 : Forces 13 101 12 [1,4,0,9,10,3,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step308017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308019⟩, True.intro⟩, step308020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308021 : Forces 13 101 13 [1,4,0,9,10,3,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step308022 : Forces 13 101 13 [1,4,12,9,10,3,0,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step420088 : Forces 13 101 15 [1,4,0,9,10,3,12,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420089 : Forces 13 101 15 [1,4,14,9,10,3,12,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step420090 : Forces 13 101 15 [1,4,0,9,10,3,12,11,7,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step380397 : Forces 13 101 14 [1,4,0,9,10,3,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step420088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308023 : Forces 13 101 13 [1,4,0,9,10,3,12,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step380397
  decide +kernel

theorem step308024 : Forces 13 101 13 [1,4,0,9,10,3,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step215219 : Forces 13 101 12 [1,4,0,9,10,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step308021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308023⟩, True.intro⟩, True.intro⟩, step308024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215220 : Forces 13 101 12 [1,4,0,9,10,3,0,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step138173 : Forces 13 101 11 [1,4,0,9,10,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215218⟩, step215219⟩, True.intro⟩, step215220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215221 : Forces 13 101 12 [1,4,0,9,0,3,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step308025 : Forces 13 101 13 [1,4,11,9,0,3,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step308026 : Forces 13 101 13 [1,4,11,9,12,3,10,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step308027 : Forces 13 101 13 [1,4,11,9,0,3,10,12,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step308028 : Forces 13 101 13 [1,4,11,9,0,3,10,0,7,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step215222 : Forces 13 101 12 [1,4,11,9,0,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step308025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308026⟩, True.intro⟩, True.intro⟩, step308027⟩, True.intro⟩, step308028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308029 : Forces 13 101 13 [1,4,0,9,11,3,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step308030 : Forces 13 101 13 [1,4,12,9,11,3,10,0,7,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step439279 : Forces 13 101 16 [1,4,0,9,11,3,10,12,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439280 : Forces 13 101 16 [1,4,15,9,11,3,10,12,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step439281 : Forces 13 101 16 [1,4,0,9,11,3,10,12,7,15,6,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step420091 : Forces 13 101 15 [1,4,0,9,11,3,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step439279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380398 : Forces 13 101 14 [1,4,0,9,11,3,10,12,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step420091
  decide +kernel

theorem step308031 : Forces 13 101 13 [1,4,0,9,11,3,10,12,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step380398
  decide +kernel

theorem step308032 : Forces 13 101 13 [1,4,0,9,11,3,10,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step215223 : Forces 13 101 12 [1,4,0,9,11,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step308029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308031⟩, True.intro⟩, step308032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308033 : Forces 13 101 13 [1,4,0,9,0,3,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308034 : Forces 13 101 13 [1,4,12,9,0,3,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step308035 : Forces 13 101 13 [1,4,0,9,12,3,10,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step308036 : Forces 13 101 13 [1,4,0,9,0,3,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step215224 : Forces 13 101 12 [1,4,0,9,0,3,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step308033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308034⟩, True.intro⟩, step308035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308037 : Forces 13 101 13 [1,4,0,9,0,3,10,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308038 : Forces 13 101 13 [1,4,12,9,0,3,10,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step308039 : Forces 13 101 13 [1,4,0,9,12,3,10,0,7,11,6,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step308040 : Forces 13 101 13 [1,4,0,9,0,3,10,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step215225 : Forces 13 101 12 [1,4,0,9,0,3,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step308037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308038⟩, True.intro⟩, step308039⟩, True.intro⟩, True.intro⟩, step308040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138174 : Forces 13 101 11 [1,4,0,9,0,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215222⟩, True.intro⟩, step215223⟩, True.intro⟩, True.intro⟩, step215224⟩, True.intro⟩, step215225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215226 : Forces 13 101 12 [1,4,0,9,0,3,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308041 : Forces 13 101 13 [1,4,11,9,0,3,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308042 : Forces 13 101 13 [1,4,11,9,12,3,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step308043 : Forces 13 101 13 [1,4,11,9,0,3,12,10,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step308044 : Forces 13 101 13 [1,4,11,9,0,3,0,10,7,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step215227 : Forces 13 101 12 [1,4,11,9,0,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step308041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308042⟩, True.intro⟩, step308043⟩, True.intro⟩, True.intro⟩, step308044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308045 : Forces 13 101 13 [1,4,0,9,11,3,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step308046 : Forces 13 101 13 [1,4,12,9,11,3,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step380399 : Forces 13 101 14 [1,4,0,9,11,3,12,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step380400 : Forces 13 101 14 [1,4,13,9,11,3,12,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step380401 : Forces 13 101 14 [1,4,0,9,11,3,12,10,7,13,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step308047 : Forces 13 101 13 [1,4,0,9,11,3,12,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step380399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308048 : Forces 13 101 13 [1,4,0,9,11,3,0,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step215228 : Forces 13 101 12 [1,4,0,9,11,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step308045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308047⟩, True.intro⟩, True.intro⟩, step308048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308049 : Forces 13 101 13 [1,4,0,9,0,3,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308050 : Forces 13 101 13 [1,4,12,9,0,3,11,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step308051 : Forces 13 101 13 [1,4,0,9,12,3,11,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step308052 : Forces 13 101 13 [1,4,0,9,0,3,11,10,7,12,6,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step215229 : Forces 13 101 12 [1,4,0,9,0,3,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step308049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308050⟩, True.intro⟩, step308051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215230 : Forces 13 101 12 [1,4,0,9,0,3,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step138175 : Forces 13 101 11 [1,4,0,9,0,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step215226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215227⟩, True.intro⟩, step215228⟩, True.intro⟩, step215229⟩, True.intro⟩, True.intro⟩, step215230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215231 : Forces 13 101 12 [1,4,0,9,0,3,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215232 : Forces 13 101 12 [1,4,11,9,0,3,0,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step215233 : Forces 13 101 12 [1,4,0,9,11,3,0,0,7,10,6,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step308053 : Forces 13 101 13 [1,4,0,9,0,3,11,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step308054 : Forces 13 101 13 [1,4,12,9,0,3,11,0,7,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step380402 : Forces 13 101 14 [1,4,0,9,12,3,11,0,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step380403 : Forces 13 101 14 [1,4,13,9,12,3,11,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380404 : Forces 13 101 14 [1,4,0,9,12,3,11,13,7,10,6,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step308055 : Forces 13 101 13 [1,4,0,9,12,3,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step380402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308056 : Forces 13 101 13 [1,4,0,9,0,3,11,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step215234 : Forces 13 101 12 [1,4,0,9,0,3,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step308053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308054⟩, True.intro⟩, step308055⟩, True.intro⟩, True.intro⟩, step308056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215235 : Forces 13 101 12 [1,4,0,9,0,3,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step138176 : Forces 13 101 11 [1,4,0,9,0,3,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step215231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215232⟩, True.intro⟩, step215233⟩, True.intro⟩, step215234⟩, step215235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77882 : Forces 13 101 10 [1,4,0,9,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step138171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138172⟩, True.intro⟩, step138173⟩, True.intro⟩, step138174⟩, step138175⟩, True.intro⟩, step138176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138177 : Forces 13 101 11 [1,4,0,0,9,3,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step215236 : Forces 13 101 12 [1,4,10,0,9,3,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step215237 : Forces 13 101 12 [1,4,10,11,9,3,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step215238 : Forces 13 101 12 [1,4,10,0,9,3,11,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step380405 : Forces 13 101 14 [1,4,10,0,9,3,0,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380406 : Forces 13 101 14 [1,4,10,13,9,3,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380407 : Forces 13 101 14 [1,4,10,0,9,3,13,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step447084 : Forces 13 101 17 [1,4,10,0,9,3,0,11,7,13,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447085 : Forces 13 101 17 [1,4,10,16,9,3,0,11,7,13,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step447086 : Forces 13 101 17 [1,4,10,0,9,3,16,11,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step439282 : Forces 13 101 16 [1,4,10,0,9,3,0,11,7,13,6,2] [] Required := by
  refine splitGap ?_ step447084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447085⟩, True.intro⟩, True.intro⟩, step447086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420092 : Forces 13 101 15 [1,4,10,0,9,3,0,11,7,13,6,2] [] Required := by
  refine advance 0 3 ?_ step439282
  decide +kernel

theorem step380408 : Forces 13 101 14 [1,4,10,0,9,3,0,11,7,13,6,2] [] Required := by
  refine advance 1 3 ?_ step420092
  decide +kernel

theorem step308057 : Forces 13 101 13 [1,4,10,0,9,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step380405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380406⟩, True.intro⟩, True.intro⟩, step380407⟩, True.intro⟩, True.intro⟩, step380408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215239 : Forces 13 101 12 [1,4,10,0,9,3,0,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step308057
  decide +kernel

theorem step215240 : Forces 13 101 12 [1,4,10,0,9,3,0,0,7,11,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x4cf1ce61a2106),(3333,p 0x133c73982108)] ?_
  decide +kernel

theorem step138178 : Forces 13 101 11 [1,4,10,0,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215237⟩, True.intro⟩, True.intro⟩, step215238⟩, step215239⟩, True.intro⟩, step215240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215241 : Forces 13 101 12 [1,4,0,10,9,3,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step215242 : Forces 13 101 12 [1,4,11,10,9,3,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step380409 : Forces 13 101 14 [1,4,0,10,9,3,11,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380410 : Forces 13 101 14 [1,4,13,10,9,3,11,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step439283 : Forces 13 101 16 [1,4,0,10,9,3,11,13,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439284 : Forces 13 101 16 [1,4,15,10,9,3,11,13,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step439285 : Forces 13 101 16 [1,4,0,10,9,3,11,13,7,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step420093 : Forces 13 101 15 [1,4,0,10,9,3,11,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step439283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380411 : Forces 13 101 14 [1,4,0,10,9,3,11,13,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step420093
  decide +kernel

theorem step380412 : Forces 13 101 14 [1,4,0,10,9,3,11,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step308058 : Forces 13 101 13 [1,4,0,10,9,3,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step380409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380411⟩, True.intro⟩, step380412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215243 : Forces 13 101 12 [1,4,0,10,9,3,11,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step308058
  decide +kernel

theorem step380413 : Forces 13 101 14 [1,4,0,10,9,3,0,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380414 : Forces 13 101 14 [1,4,13,10,9,3,0,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step420094 : Forces 13 101 15 [1,4,0,10,9,3,13,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420095 : Forces 13 101 15 [1,4,14,10,9,3,13,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step420096 : Forces 13 101 15 [1,4,0,10,9,3,13,11,7,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step380415 : Forces 13 101 14 [1,4,0,10,9,3,13,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step420094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380416 : Forces 13 101 14 [1,4,0,10,9,3,0,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step308059 : Forces 13 101 13 [1,4,0,10,9,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step380413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380415⟩, True.intro⟩, True.intro⟩, step380416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215244 : Forces 13 101 12 [1,4,0,10,9,3,0,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step308059
  decide +kernel

theorem step215245 : Forces 13 101 12 [1,4,0,10,9,3,0,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step138179 : Forces 13 101 11 [1,4,0,10,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215243⟩, step215244⟩, True.intro⟩, step215245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215246 : Forces 13 101 12 [1,4,0,0,9,3,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step215247 : Forces 13 101 12 [1,4,11,0,9,3,10,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step420097 : Forces 13 101 15 [1,4,0,11,9,3,10,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step439286 : Forces 13 101 16 [1,4,14,11,9,3,10,0,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439287 : Forces 13 101 16 [1,4,14,11,9,3,10,15,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step439288 : Forces 13 101 16 [1,4,14,11,9,3,10,0,7,15,6,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step420098 : Forces 13 101 15 [1,4,14,11,9,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step439286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439287⟩, True.intro⟩, step439288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439289 : Forces 13 101 16 [1,4,0,11,9,3,10,14,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439290 : Forces 13 101 16 [1,4,15,11,9,3,10,14,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step439291 : Forces 13 101 16 [1,4,0,11,9,3,10,14,7,15,6,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step420099 : Forces 13 101 15 [1,4,0,11,9,3,10,14,7,0,6,2] [] Required := by
  refine splitGap ?_ step439289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420100 : Forces 13 101 15 [1,4,0,11,9,3,10,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380417 : Forces 13 101 14 [1,4,0,11,9,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step420097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420099⟩, True.intro⟩, step420100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308060 : Forces 13 101 13 [1,4,0,11,9,3,10,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step380417
  decide +kernel

theorem step215248 : Forces 13 101 12 [1,4,0,11,9,3,10,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step308060
  decide +kernel

theorem step420101 : Forces 13 101 15 [1,4,0,0,9,3,10,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step420102 : Forces 13 101 15 [1,4,14,0,9,3,10,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step439292 : Forces 13 101 16 [1,4,0,14,9,3,10,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439293 : Forces 13 101 16 [1,4,15,14,9,3,10,11,7,0,6,2] [] Required := by
  refine collision 1 4 4 8 33 ?_
  decide +kernel

theorem step439294 : Forces 13 101 16 [1,4,0,14,9,3,10,11,7,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step420103 : Forces 13 101 15 [1,4,0,14,9,3,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step439292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420104 : Forces 13 101 15 [1,4,0,0,9,3,10,11,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380418 : Forces 13 101 14 [1,4,0,0,9,3,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step420101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420102⟩, step420103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308061 : Forces 13 101 13 [1,4,0,0,9,3,10,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step380418
  decide +kernel

theorem step215249 : Forces 13 101 12 [1,4,0,0,9,3,10,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step308061
  decide +kernel

theorem step215250 : Forces 13 101 12 [1,4,0,0,9,3,10,0,7,11,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step138180 : Forces 13 101 11 [1,4,0,0,9,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215247⟩, step215248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215249⟩, True.intro⟩, step215250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215251 : Forces 13 101 12 [1,4,0,0,9,3,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step380419 : Forces 13 101 14 [1,4,11,0,9,3,0,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380420 : Forces 13 101 14 [1,4,11,13,9,3,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380421 : Forces 13 101 14 [1,4,11,0,9,3,13,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step420105 : Forces 13 101 15 [1,4,11,0,9,3,0,10,7,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step420106 : Forces 13 101 15 [1,4,11,14,9,3,0,10,7,13,6,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step420107 : Forces 13 101 15 [1,4,11,0,9,3,14,10,7,13,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step380422 : Forces 13 101 14 [1,4,11,0,9,3,0,10,7,13,6,2] [] Required := by
  refine splitGap ?_ step420105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420106⟩, True.intro⟩, True.intro⟩, step420107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308062 : Forces 13 101 13 [1,4,11,0,9,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step380419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380420⟩, True.intro⟩, True.intro⟩, step380421⟩, True.intro⟩, True.intro⟩, step380422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215252 : Forces 13 101 12 [1,4,11,0,9,3,0,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step308062
  decide +kernel

theorem step380423 : Forces 13 101 14 [1,4,0,11,9,3,0,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step380424 : Forces 13 101 14 [1,4,13,11,9,3,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step380425 : Forces 13 101 14 [1,4,0,11,9,3,13,10,7,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step380426 : Forces 13 101 14 [1,4,0,11,9,3,0,10,7,13,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step308063 : Forces 13 101 13 [1,4,0,11,9,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step380423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380425⟩, True.intro⟩, True.intro⟩, step380426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215253 : Forces 13 101 12 [1,4,0,11,9,3,0,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step308063
  decide +kernel

theorem step380427 : Forces 13 101 14 [1,4,0,0,9,3,11,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step380428 : Forces 13 101 14 [1,4,13,0,9,3,11,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step439295 : Forces 13 101 16 [1,4,0,13,9,3,11,10,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439296 : Forces 13 101 16 [1,4,15,13,9,3,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step439297 : Forces 13 101 16 [1,4,0,13,9,3,11,10,7,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step420108 : Forces 13 101 15 [1,4,0,13,9,3,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step439295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380429 : Forces 13 101 14 [1,4,0,13,9,3,11,10,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step420108
  decide +kernel

theorem step380430 : Forces 13 101 14 [1,4,0,0,9,3,11,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step308064 : Forces 13 101 13 [1,4,0,0,9,3,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step380427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380428⟩, step380429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215254 : Forces 13 101 12 [1,4,0,0,9,3,11,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step308064
  decide +kernel

theorem step215255 : Forces 13 101 12 [1,4,0,0,9,3,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step138181 : Forces 13 101 11 [1,4,0,0,9,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step215251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215252⟩, step215253⟩, True.intro⟩, True.intro⟩, step215254⟩, True.intro⟩, True.intro⟩, step215255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215256 : Forces 13 101 12 [1,4,0,0,9,3,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step215257 : Forces 13 101 12 [1,4,11,0,9,3,0,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step215258 : Forces 13 101 12 [1,4,0,11,9,3,0,0,7,10,6,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step215259 : Forces 13 101 12 [1,4,0,0,9,3,11,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step215260 : Forces 13 101 12 [1,4,0,0,9,3,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step138182 : Forces 13 101 11 [1,4,0,0,9,3,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step215256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215257⟩, step215258⟩, True.intro⟩, True.intro⟩, step215259⟩, step215260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77883 : Forces 13 101 10 [1,4,0,0,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step138177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138178⟩, step138179⟩, True.intro⟩, True.intro⟩, step138180⟩, step138181⟩, True.intro⟩, step138182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138183 : Forces 13 101 11 [1,4,0,0,0,3,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step215261 : Forces 13 101 12 [1,4,10,0,0,3,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step380431 : Forces 13 101 14 [1,4,10,11,0,3,9,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380432 : Forces 13 101 14 [1,4,10,11,13,3,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step380433 : Forces 13 101 14 [1,4,10,11,0,3,9,13,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step380434 : Forces 13 101 14 [1,4,10,11,0,3,9,0,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step308065 : Forces 13 101 13 [1,4,10,11,0,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step380431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380432⟩, True.intro⟩, True.intro⟩, step380433⟩, True.intro⟩, step380434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215262 : Forces 13 101 12 [1,4,10,11,0,3,9,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308065
  decide +kernel

theorem step215263 : Forces 13 101 12 [1,4,10,0,11,3,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step380435 : Forces 13 101 14 [1,4,10,0,0,3,9,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step380436 : Forces 13 101 14 [1,4,10,13,0,3,9,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step380437 : Forces 13 101 14 [1,4,10,0,13,3,9,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step380438 : Forces 13 101 14 [1,4,10,0,0,3,9,11,7,13,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step308066 : Forces 13 101 13 [1,4,10,0,0,3,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step380435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380436⟩, step380437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215264 : Forces 13 101 12 [1,4,10,0,0,3,9,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308066
  decide +kernel

theorem step215265 : Forces 13 101 12 [1,4,10,0,0,3,9,0,7,11,6,2] [] Required := by
  refine priced 16 [(2,p 0x264a0e21061e68841842082102),(1,p 0x99083884186922106),(2,p 0x21081a2108)] ?_
  decide +kernel

theorem step138184 : Forces 13 101 11 [1,4,10,0,0,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215262⟩, step215263⟩, True.intro⟩, True.intro⟩, step215264⟩, True.intro⟩, step215265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215266 : Forces 13 101 12 [1,4,0,10,0,3,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step380439 : Forces 13 101 14 [1,4,11,10,0,3,9,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380440 : Forces 13 101 14 [1,4,11,10,13,3,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step380441 : Forces 13 101 14 [1,4,11,10,0,3,9,13,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step380442 : Forces 13 101 14 [1,4,11,10,0,3,9,0,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step308067 : Forces 13 101 13 [1,4,11,10,0,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step380439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380440⟩, True.intro⟩, True.intro⟩, step380441⟩, True.intro⟩, step380442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215267 : Forces 13 101 12 [1,4,11,10,0,3,9,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308067
  decide +kernel

theorem step380443 : Forces 13 101 14 [1,4,0,10,11,3,9,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380444 : Forces 13 101 14 [1,4,13,10,11,3,9,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step439298 : Forces 13 101 16 [1,4,0,10,11,3,9,13,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439299 : Forces 13 101 16 [1,4,15,10,11,3,9,13,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step439300 : Forces 13 101 16 [1,4,0,10,11,3,9,13,7,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step420109 : Forces 13 101 15 [1,4,0,10,11,3,9,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step439298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380445 : Forces 13 101 14 [1,4,0,10,11,3,9,13,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step420109
  decide +kernel

theorem step380446 : Forces 13 101 14 [1,4,0,10,11,3,9,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step308068 : Forces 13 101 13 [1,4,0,10,11,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step380443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380445⟩, True.intro⟩, step380446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215268 : Forces 13 101 12 [1,4,0,10,11,3,9,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308068
  decide +kernel

theorem step380447 : Forces 13 101 14 [1,4,0,10,0,3,9,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380448 : Forces 13 101 14 [1,4,13,10,0,3,9,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step380449 : Forces 13 101 14 [1,4,0,10,13,3,9,11,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step380450 : Forces 13 101 14 [1,4,0,10,0,3,9,11,7,13,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step308069 : Forces 13 101 13 [1,4,0,10,0,3,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step380447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380448⟩, True.intro⟩, step380449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215269 : Forces 13 101 12 [1,4,0,10,0,3,9,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308069
  decide +kernel

theorem step380451 : Forces 13 101 14 [1,4,0,10,0,3,9,0,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380452 : Forces 13 101 14 [1,4,13,10,0,3,9,0,7,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380453 : Forces 13 101 14 [1,4,0,10,13,3,9,0,7,11,6,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step420110 : Forces 13 101 15 [1,4,0,10,0,3,9,13,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420111 : Forces 13 101 15 [1,4,14,10,0,3,9,13,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420112 : Forces 13 101 15 [1,4,0,10,14,3,9,13,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step380454 : Forces 13 101 14 [1,4,0,10,0,3,9,13,7,11,6,2] [] Required := by
  refine splitGap ?_ step420110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420111⟩, True.intro⟩, step420112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308070 : Forces 13 101 13 [1,4,0,10,0,3,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step380451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380452⟩, True.intro⟩, step380453⟩, True.intro⟩, True.intro⟩, step380454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215270 : Forces 13 101 12 [1,4,0,10,0,3,9,0,7,11,6,2] [] Required := by
  refine advance 5 7 ?_ step308070
  decide +kernel

theorem step138185 : Forces 13 101 11 [1,4,0,10,0,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215267⟩, True.intro⟩, step215268⟩, True.intro⟩, True.intro⟩, step215269⟩, True.intro⟩, step215270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215271 : Forces 13 101 12 [1,4,0,0,10,3,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step215272 : Forces 13 101 12 [1,4,11,0,10,3,9,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step420113 : Forces 13 101 15 [1,4,0,11,10,3,9,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step439301 : Forces 13 101 16 [1,4,14,11,10,3,9,0,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439302 : Forces 13 101 16 [1,4,14,11,10,3,9,15,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step439303 : Forces 13 101 16 [1,4,14,11,10,3,9,0,7,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step420114 : Forces 13 101 15 [1,4,14,11,10,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step439301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439302⟩, True.intro⟩, step439303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420115 : Forces 13 101 15 [1,4,0,11,10,3,9,14,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step420116 : Forces 13 101 15 [1,4,0,11,10,3,9,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380455 : Forces 13 101 14 [1,4,0,11,10,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step420113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420115⟩, True.intro⟩, step420116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308071 : Forces 13 101 13 [1,4,0,11,10,3,9,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step380455
  decide +kernel

theorem step215273 : Forces 13 101 12 [1,4,0,11,10,3,9,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308071
  decide +kernel

theorem step420117 : Forces 13 101 15 [1,4,0,0,10,3,9,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step420118 : Forces 13 101 15 [1,4,14,0,10,3,9,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step420119 : Forces 13 101 15 [1,4,0,14,10,3,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step420120 : Forces 13 101 15 [1,4,0,0,10,3,9,11,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380456 : Forces 13 101 14 [1,4,0,0,10,3,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step420117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420118⟩, step420119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308072 : Forces 13 101 13 [1,4,0,0,10,3,9,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step380456
  decide +kernel

theorem step215274 : Forces 13 101 12 [1,4,0,0,10,3,9,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308072
  decide +kernel

theorem step420121 : Forces 13 101 15 [1,4,0,0,10,3,9,0,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step420122 : Forces 13 101 15 [1,4,14,0,10,3,9,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420123 : Forces 13 101 15 [1,4,0,14,10,3,9,0,7,11,6,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step420124 : Forces 13 101 15 [1,4,0,0,10,3,9,14,7,11,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step380457 : Forces 13 101 14 [1,4,0,0,10,3,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step420121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420122⟩, step420123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308073 : Forces 13 101 13 [1,4,0,0,10,3,9,0,7,11,6,2] [] Required := by
  refine advance 4 6 ?_ step380457
  decide +kernel

theorem step215275 : Forces 13 101 12 [1,4,0,0,10,3,9,0,7,11,6,2] [] Required := by
  refine advance 5 7 ?_ step308073
  decide +kernel

theorem step138186 : Forces 13 101 11 [1,4,0,0,10,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step215271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215272⟩, step215273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215274⟩, True.intro⟩, step215275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215276 : Forces 13 101 12 [1,4,0,0,0,3,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step380458 : Forces 13 101 14 [1,4,11,0,0,3,9,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step380459 : Forces 13 101 14 [1,4,11,13,0,3,9,10,7,0,6,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step380460 : Forces 13 101 14 [1,4,11,0,13,3,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380461 : Forces 13 101 14 [1,4,11,0,0,3,9,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step308074 : Forces 13 101 13 [1,4,11,0,0,3,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step380458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380459⟩, step380460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215277 : Forces 13 101 12 [1,4,11,0,0,3,9,10,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308074
  decide +kernel

theorem step380462 : Forces 13 101 14 [1,4,0,11,0,3,9,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380463 : Forces 13 101 14 [1,4,13,11,0,3,9,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step420125 : Forces 13 101 15 [1,4,0,11,13,3,9,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420126 : Forces 13 101 15 [1,4,14,11,13,3,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step420127 : Forces 13 101 15 [1,4,0,11,13,3,9,10,7,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step380464 : Forces 13 101 14 [1,4,0,11,13,3,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step420125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380465 : Forces 13 101 14 [1,4,0,11,0,3,9,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step308075 : Forces 13 101 13 [1,4,0,11,0,3,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step380462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380463⟩, True.intro⟩, step380464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215278 : Forces 13 101 12 [1,4,0,11,0,3,9,10,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308075
  decide +kernel

theorem step380466 : Forces 13 101 14 [1,4,0,0,11,3,9,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step380467 : Forces 13 101 14 [1,4,13,0,11,3,9,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step439304 : Forces 13 101 16 [1,4,0,13,11,3,9,10,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439305 : Forces 13 101 16 [1,4,15,13,11,3,9,10,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step439306 : Forces 13 101 16 [1,4,0,13,11,3,9,10,7,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step420128 : Forces 13 101 15 [1,4,0,13,11,3,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step439304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380468 : Forces 13 101 14 [1,4,0,13,11,3,9,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step420128
  decide +kernel

theorem step380469 : Forces 13 101 14 [1,4,0,0,11,3,9,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step308076 : Forces 13 101 13 [1,4,0,0,11,3,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step380466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380467⟩, step380468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215279 : Forces 13 101 12 [1,4,0,0,11,3,9,10,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step308076
  decide +kernel

theorem step215280 : Forces 13 101 12 [1,4,0,0,0,3,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step138187 : Forces 13 101 11 [1,4,0,0,0,3,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step215276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215277⟩, step215278⟩, step215279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215281 : Forces 13 101 12 [1,4,0,0,0,3,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step215282 : Forces 13 101 12 [1,4,11,0,0,3,9,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step380470 : Forces 13 101 14 [1,4,0,11,0,3,9,0,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380471 : Forces 13 101 14 [1,4,13,11,0,3,9,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step380472 : Forces 13 101 14 [1,4,0,11,13,3,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step380473 : Forces 13 101 14 [1,4,0,11,0,3,9,13,7,10,6,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step308077 : Forces 13 101 13 [1,4,0,11,0,3,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step380470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380471⟩, True.intro⟩, step380472⟩, True.intro⟩, True.intro⟩, step380473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215283 : Forces 13 101 12 [1,4,0,11,0,3,9,0,7,10,6,2] [] Required := by
  refine advance 5 7 ?_ step308077
  decide +kernel

theorem step215284 : Forces 13 101 12 [1,4,0,0,11,3,9,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step215285 : Forces 13 101 12 [1,4,0,0,0,3,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step138188 : Forces 13 101 11 [1,4,0,0,0,3,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step215281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215282⟩, step215283⟩, step215284⟩, True.intro⟩, True.intro⟩, step215285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77884 : Forces 13 101 10 [1,4,0,0,0,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step138183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138184⟩, step138185⟩, step138186⟩, True.intro⟩, True.intro⟩, step138187⟩, True.intro⟩, step138188⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

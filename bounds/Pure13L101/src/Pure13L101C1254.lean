import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37529 : Forces 13 101 9 [1,0,7,5,0,3,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step37530 : Forces 13 101 9 [1,8,7,5,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x6534d11ce61a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step37531 : Forces 13 101 9 [1,0,7,5,8,3,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step78966 : Forces 13 101 10 [1,0,7,5,0,3,8,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step78967 : Forces 13 101 10 [1,9,7,5,0,3,8,0,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x32aa6420e21061a3148)] ?_
  decide +kernel

theorem step78968 : Forces 13 101 10 [1,0,7,5,9,3,8,0,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step139291 : Forces 13 101 11 [1,0,7,5,0,3,8,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step139292 : Forces 13 101 11 [1,10,7,5,0,3,8,9,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step139293 : Forces 13 101 11 [1,0,7,5,10,3,8,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step139294 : Forces 13 101 11 [1,0,7,5,0,3,8,9,10,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step381014 : Forces 13 101 14 [1,0,7,5,0,3,8,9,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step381015 : Forces 13 101 14 [1,13,7,5,0,3,8,9,0,10,4,2] [] Required := by
  refine collision 0 2 9 11 14 ?_
  decide +kernel

theorem step381016 : Forces 13 101 14 [1,0,7,5,13,3,8,9,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step381017 : Forces 13 101 14 [1,0,7,5,0,3,8,9,13,10,4,2] [] Required := by
  refine priced 10001 [(471,p 0x22414818a3162882),(117,p 0x1e394814a3162082),(118,p 0x1e394814a3122082),(235,p 0xf18a4122082),(353,p 0xd18a4122082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step309091 : Forces 13 101 13 [1,0,7,5,0,3,8,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step381014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step381015⟩, True.intro⟩, True.intro⟩, step381016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216321 : Forces 13 101 12 [1,0,7,5,0,3,8,9,0,10,4,2] [] Required := by
  refine advance 2 4 ?_ step309091
  decide +kernel

theorem step139295 : Forces 13 101 11 [1,0,7,5,0,3,8,9,0,10,4,2] [] Required := by
  refine advance 5 7 ?_ step216321
  decide +kernel

theorem step78969 : Forces 13 101 10 [1,0,7,5,0,3,8,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step139291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139292⟩, True.intro⟩, True.intro⟩, step139293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139294⟩, step139295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78970 : Forces 13 101 10 [1,0,7,5,0,3,8,0,9,0,4,2] [] Required := by
  refine priced 10002 [(185,p 0x1931492a4a0e250622394818a3122082),(185,p 0x1931492a4a0e25061e314818a3122082),(186,p 0x1931492a4a0e25061e314814a3122082),(370,p 0x193149264a0e25061e314814a3122082),(370,p 0xc98a493250710830f18a4122082),(185,p 0xc96a493250710830f18a4122082),(186,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step78971 : Forces 13 101 10 [1,0,7,5,0,3,8,0,0,9,4,2] [] Required := by
  refine priced 8 [(1,p 0xcaa4a0e25061e394818a3122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step37532 : Forces 13 101 9 [1,0,7,5,0,3,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step78966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78967⟩, True.intro⟩, True.intro⟩, step78968⟩, True.intro⟩, True.intro⟩, step78969⟩, step78970⟩, step78971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78972 : Forces 13 101 10 [1,0,7,5,0,3,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step78973 : Forces 13 101 10 [1,9,7,5,0,3,0,8,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step78974 : Forces 13 101 10 [1,0,7,5,9,3,0,8,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step78975 : Forces 13 101 10 [1,0,7,5,0,3,9,8,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step78976 : Forces 13 101 10 [1,0,7,5,0,3,0,8,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step139296 : Forces 13 101 11 [1,0,7,5,0,3,0,8,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step139297 : Forces 13 101 11 [1,10,7,5,0,3,0,8,0,9,4,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94941120e61a3148),(1428,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step139298 : Forces 13 101 11 [1,0,7,5,10,3,0,8,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step139299 : Forces 13 101 11 [1,0,7,5,0,3,10,8,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step139300 : Forces 13 101 11 [1,0,7,5,0,3,0,8,10,9,4,2] [] Required := by
  refine priced 10000 [(1250,p 0x1120e61e314818a3122082),(625,p 0x2241cc18a50e1882),(1250,p 0x39ce)] ?_
  decide +kernel

theorem step78977 : Forces 13 101 10 [1,0,7,5,0,3,0,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step139296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139297⟩, True.intro⟩, True.intro⟩, step139298⟩, True.intro⟩, step139299⟩, True.intro⟩, step139300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37533 : Forces 13 101 9 [1,0,7,5,0,3,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step78972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78973⟩, True.intro⟩, True.intro⟩, step78974⟩, True.intro⟩, step78975⟩, True.intro⟩, step78976⟩, step78977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37534 : Forces 13 101 9 [1,0,7,5,0,3,0,0,8,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d324e61a314818a3122082)] ?_
  decide +kernel

theorem step37535 : Forces 13 101 9 [1,0,7,5,0,3,0,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step16860 : Forces 13 101 8 [1,0,7,5,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step37529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37530⟩, True.intro⟩, True.intro⟩, step37531⟩, True.intro⟩, step37532⟩, step37533⟩, step37534⟩, step37535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16861 : Forces 13 101 8 [1,0,0,5,7,3,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(616,p 0x65965524e612728839079a3082),(142,p 0x65965320e610728739069a3082),(285,p 0x32aa278e730739438a1082),(142,p 0x65521080a1082),(284,p 0x65321080a1082)] ?_
  decide +kernel

theorem step37536 : Forces 13 101 9 [1,0,0,5,0,3,7,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step216322 : Forces 13 101 12 [1,8,0,5,0,3,7,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step309092 : Forces 13 101 13 [1,8,11,5,0,3,7,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step309093 : Forces 13 101 13 [1,8,11,5,12,3,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step309094 : Forces 13 101 13 [1,8,11,5,0,3,7,12,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step381018 : Forces 13 101 14 [1,8,11,5,0,3,7,0,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381019 : Forces 13 101 14 [1,8,11,5,13,3,7,0,12,0,4,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step381020 : Forces 13 101 14 [1,8,11,5,0,3,7,13,12,0,4,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step381021 : Forces 13 101 14 [1,8,11,5,0,3,7,0,12,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step309095 : Forces 13 101 13 [1,8,11,5,0,3,7,0,12,0,4,2] [] Required := by
  refine splitGap ?_ step381018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381019⟩, True.intro⟩, True.intro⟩, step381020⟩, True.intro⟩, step381021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309096 : Forces 13 101 13 [1,8,11,5,0,3,7,0,0,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step216323 : Forces 13 101 12 [1,8,11,5,0,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step309092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309093⟩, True.intro⟩, True.intro⟩, step309094⟩, step309095⟩, step309096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216324 : Forces 13 101 12 [1,8,0,5,11,3,7,0,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928389418420a34418820c2),(1,p 0xba64210)] ?_
  decide +kernel

theorem step309097 : Forces 13 101 13 [1,8,0,5,0,3,7,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step309098 : Forces 13 101 13 [1,8,12,5,0,3,7,11,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step309099 : Forces 13 101 13 [1,8,0,5,12,3,7,11,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x32c94940949c4a4c34418820c2)] ?_
  decide +kernel

theorem step381022 : Forces 13 101 14 [1,8,0,5,0,3,7,11,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381023 : Forces 13 101 14 [1,8,13,5,0,3,7,11,12,0,4,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step381024 : Forces 13 101 14 [1,8,0,5,13,3,7,11,12,0,4,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step420495 : Forces 13 101 15 [1,8,0,5,0,3,7,11,12,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420496 : Forces 13 101 15 [1,8,14,5,0,3,7,11,12,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step420497 : Forces 13 101 15 [1,8,0,5,14,3,7,11,12,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381025 : Forces 13 101 14 [1,8,0,5,0,3,7,11,12,13,4,2] [] Required := by
  refine splitGap ?_ step420495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420496⟩, True.intro⟩, step420497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309100 : Forces 13 101 13 [1,8,0,5,0,3,7,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step381022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381023⟩, True.intro⟩, step381024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309101 : Forces 13 101 13 [1,8,0,5,0,3,7,11,0,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step216325 : Forces 13 101 12 [1,8,0,5,0,3,7,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step309097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309098⟩, True.intro⟩, step309099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309100⟩, step309101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309102 : Forces 13 101 13 [1,8,0,5,0,3,7,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step381026 : Forces 13 101 14 [1,8,12,5,0,3,7,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step381027 : Forces 13 101 14 [1,8,12,5,13,3,7,0,11,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step381028 : Forces 13 101 14 [1,8,12,5,0,3,7,13,11,0,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step381029 : Forces 13 101 14 [1,8,12,5,0,3,7,0,11,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step309103 : Forces 13 101 13 [1,8,12,5,0,3,7,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step381026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381027⟩, True.intro⟩, True.intro⟩, step381028⟩, True.intro⟩, step381029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309104 : Forces 13 101 13 [1,8,0,5,12,3,7,0,11,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071883094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step381030 : Forces 13 101 14 [1,8,0,5,0,3,7,12,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step381031 : Forces 13 101 14 [1,8,13,5,0,3,7,12,11,0,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step381032 : Forces 13 101 14 [1,8,0,5,13,3,7,12,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step381033 : Forces 13 101 14 [1,8,0,5,0,3,7,12,11,13,4,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step309105 : Forces 13 101 13 [1,8,0,5,0,3,7,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step381030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381031⟩, True.intro⟩, step381032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381034 : Forces 13 101 14 [1,8,0,5,0,3,7,0,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381035 : Forces 13 101 14 [1,8,13,5,0,3,7,0,11,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step381036 : Forces 13 101 14 [1,8,0,5,13,3,7,0,11,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step381037 : Forces 13 101 14 [1,8,0,5,0,3,7,13,11,12,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step309106 : Forces 13 101 13 [1,8,0,5,0,3,7,0,11,12,4,2] [] Required := by
  refine splitGap ?_ step381034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381035⟩, True.intro⟩, step381036⟩, True.intro⟩, True.intro⟩, step381037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216326 : Forces 13 101 12 [1,8,0,5,0,3,7,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step309102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309103⟩, True.intro⟩, step309104⟩, True.intro⟩, True.intro⟩, step309105⟩, True.intro⟩, step309106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309107 : Forces 13 101 13 [1,8,0,5,0,3,7,0,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step309108 : Forces 13 101 13 [1,8,12,5,0,3,7,0,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step309109 : Forces 13 101 13 [1,8,0,5,12,3,7,0,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step381038 : Forces 13 101 14 [1,8,0,5,0,3,7,12,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step381039 : Forces 13 101 14 [1,8,13,5,0,3,7,12,0,11,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step420498 : Forces 13 101 15 [1,8,0,5,13,3,7,12,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420499 : Forces 13 101 15 [1,8,14,5,13,3,7,12,0,11,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step450999 : Forces 13 101 21 [1,8,0,5,13,3,7,12,14,11,4,2] [20] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step451000 : Forces 13 101 21 [1,8,20,5,13,3,7,12,14,11,4,2] [] Required := by
  refine collision 0 3 8 11 29 ?_
  decide +kernel

theorem step450946 : Forces 13 101 20 [1,8,0,5,13,3,7,12,14,11,4,2] [] Required := by
  refine splitGap ?_ step450999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step451000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450708 : Forces 13 101 19 [1,8,0,5,13,3,7,12,14,11,4,2] [] Required := by
  refine advance 6 8 ?_ step450946
  decide +kernel

theorem step450019 : Forces 13 101 18 [1,8,0,5,13,3,7,12,14,11,4,2] [] Required := by
  refine advance 3 5 ?_ step450708
  decide +kernel

theorem step447244 : Forces 13 101 17 [1,8,0,5,13,3,7,12,14,11,4,2] [] Required := by
  refine advance 9 12 ?_ step450019
  decide +kernel

theorem step439462 : Forces 13 101 16 [1,8,0,5,13,3,7,12,14,11,4,2] [] Required := by
  refine advance 4 6 ?_ step447244
  decide +kernel

theorem step420500 : Forces 13 101 15 [1,8,0,5,13,3,7,12,14,11,4,2] [] Required := by
  refine advance 9 11 ?_ step439462
  decide +kernel

theorem step381040 : Forces 13 101 14 [1,8,0,5,13,3,7,12,0,11,4,2] [] Required := by
  refine splitGap ?_ step420498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420501 : Forces 13 101 15 [1,8,0,5,0,3,7,12,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420502 : Forces 13 101 15 [1,8,14,5,0,3,7,12,13,11,4,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step420503 : Forces 13 101 15 [1,8,0,5,14,3,7,12,13,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step381041 : Forces 13 101 14 [1,8,0,5,0,3,7,12,13,11,4,2] [] Required := by
  refine splitGap ?_ step420501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420502⟩, True.intro⟩, step420503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309110 : Forces 13 101 13 [1,8,0,5,0,3,7,12,0,11,4,2] [] Required := by
  refine splitGap ?_ step381038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381039⟩, True.intro⟩, step381040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381042 : Forces 13 101 14 [1,8,0,5,0,3,7,0,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381043 : Forces 13 101 14 [1,8,13,5,0,3,7,0,12,11,4,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step381044 : Forces 13 101 14 [1,8,0,5,13,3,7,0,12,11,4,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step381045 : Forces 13 101 14 [1,8,0,5,0,3,7,13,12,11,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step309111 : Forces 13 101 13 [1,8,0,5,0,3,7,0,12,11,4,2] [] Required := by
  refine splitGap ?_ step381042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381043⟩, True.intro⟩, step381044⟩, True.intro⟩, True.intro⟩, step381045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216327 : Forces 13 101 12 [1,8,0,5,0,3,7,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step309107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309108⟩, True.intro⟩, step309109⟩, True.intro⟩, True.intro⟩, step309110⟩, step309111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139301 : Forces 13 101 11 [1,8,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step216322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216323⟩, True.intro⟩, step216324⟩, True.intro⟩, True.intro⟩, step216325⟩, step216326⟩, step216327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78978 : Forces 13 101 10 [1,8,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step139301
  decide +kernel

theorem step37537 : Forces 13 101 9 [1,8,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step78978
  decide +kernel

theorem step78979 : Forces 13 101 10 [1,0,8,5,0,3,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step78980 : Forces 13 101 10 [1,9,8,5,0,3,7,0,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step78981 : Forces 13 101 10 [1,0,8,5,9,3,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step216328 : Forces 13 101 12 [1,0,8,5,0,3,7,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step216329 : Forces 13 101 12 [1,11,8,5,0,3,7,9,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step216330 : Forces 13 101 12 [1,0,8,5,11,3,7,9,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step216331 : Forces 13 101 12 [1,0,8,5,0,3,7,9,11,0,4,2] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e314626494820a31e3882),(313,p 0x1931491e314818a3122082),(833,p 0xc98a48f18a4122082),(312,p 0xc96a48f18a4122082)] ?_
  decide +kernel

theorem step309112 : Forces 13 101 13 [1,0,8,5,0,3,7,9,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step309113 : Forces 13 101 13 [1,12,8,5,0,3,7,9,0,11,4,2] [] Required := by
  refine collision 0 2 2 4 13 ?_
  decide +kernel

theorem step309114 : Forces 13 101 13 [1,0,8,5,12,3,7,9,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step309115 : Forces 13 101 13 [1,0,8,5,0,3,7,9,12,11,4,2] [] Required := by
  refine priced 10001 [(385,p 0x2241481ca3162882),(384,p 0x1e394814a3122082),(2308,p 0x14a50a1082)] ?_
  decide +kernel

theorem step216332 : Forces 13 101 12 [1,0,8,5,0,3,7,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step309112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step309113⟩, True.intro⟩, True.intro⟩, step309114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139302 : Forces 13 101 11 [1,0,8,5,0,3,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step216328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216329⟩, True.intro⟩, True.intro⟩, step216330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216331⟩, step216332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78982 : Forces 13 101 10 [1,0,8,5,0,3,7,9,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step139302
  decide +kernel

theorem step78983 : Forces 13 101 10 [1,0,8,5,0,3,7,0,9,0,4,2] [] Required := by
  refine priced 10002 [(185,p 0x1931492a4a0e250622394818a3122082),(185,p 0x1931492a4a0e25061e314818a3122082),(186,p 0x1931492a4a0e25061e314814a3122082),(370,p 0x193149264a0e25061e314814a3122082),(370,p 0xc98a493250710830f18a4122082),(185,p 0xc96a493250710830f18a4122082),(186,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step78984 : Forces 13 101 10 [1,0,8,5,0,3,7,0,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step37538 : Forces 13 101 9 [1,0,8,5,0,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step78979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78980⟩, True.intro⟩, True.intro⟩, step78981⟩, True.intro⟩, True.intro⟩, step78982⟩, step78983⟩, step78984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37539 : Forces 13 101 9 [1,0,0,5,8,3,7,0,0,0,4,2] [] Required := by
  refine priced 10002 [(182,p 0x32cb2620e310614828941089e3882),(909,p 0xcb299283884184922082),(545,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step78985 : Forces 13 101 10 [1,0,0,5,0,3,7,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step78986 : Forces 13 101 10 [1,9,0,5,0,3,7,8,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step216333 : Forces 13 101 12 [1,0,9,5,0,3,7,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step381046 : Forces 13 101 14 [1,11,9,5,0,3,7,8,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step381047 : Forces 13 101 14 [1,11,9,5,13,3,7,8,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step381048 : Forces 13 101 14 [1,11,9,5,0,3,7,8,13,0,4,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step381049 : Forces 13 101 14 [1,11,9,5,0,3,7,8,0,13,4,2] [] Required := by
  refine priced 4 [(1,p 0x1525281a2948),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step309116 : Forces 13 101 13 [1,11,9,5,0,3,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step381046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381048⟩, step381049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216334 : Forces 13 101 12 [1,11,9,5,0,3,7,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step309116
  decide +kernel

theorem step216335 : Forces 13 101 12 [1,0,9,5,11,3,7,8,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step216336 : Forces 13 101 12 [1,0,9,5,0,3,7,8,11,0,4,2] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e314626494820a31e3882),(313,p 0x1931491e314818a3122082),(833,p 0xc98a48f18a4122082),(312,p 0xc96a48f18a4122082)] ?_
  decide +kernel

theorem step216337 : Forces 13 101 12 [1,0,9,5,0,3,7,8,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step139303 : Forces 13 101 11 [1,0,9,5,0,3,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step216333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step216334⟩, True.intro⟩, True.intro⟩, step216335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216336⟩, step216337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78987 : Forces 13 101 10 [1,0,9,5,0,3,7,8,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step139303
  decide +kernel

theorem step78988 : Forces 13 101 10 [1,0,0,5,9,3,7,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step78989 : Forces 13 101 10 [1,0,0,5,0,3,7,8,9,0,4,2] [] Required := by
  refine priced 9998 [(224,p 0x19314918a40c51c628c4c929089e3882),(32,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082),(481,p 0xa1082)] ?_
  decide +kernel

theorem step78990 : Forces 13 101 10 [1,0,0,5,0,3,7,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step37540 : Forces 13 101 9 [1,0,0,5,0,3,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step78985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78986⟩, step78987⟩, True.intro⟩, step78988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78989⟩, step78990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37541 : Forces 13 101 9 [1,0,0,5,0,3,7,0,8,0,4,2] [] Required := by
  refine priced 10003 [(312,p 0x32629254941c4a0c3c72906922082),(626,p 0x32629254941c4a0c3c72904922082),(312,p 0x3262924c941c4a0c3c72904922082),(313,p 0x325a924c941c420c3c72904922082),(312,p 0xa1082)] ?_
  decide +kernel

theorem step78991 : Forces 13 101 10 [1,0,0,5,0,3,7,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step78992 : Forces 13 101 10 [1,9,0,5,0,3,7,0,0,8,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step78993 : Forces 13 101 10 [1,0,9,5,0,3,7,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step78994 : Forces 13 101 10 [1,0,0,5,9,3,7,0,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step78995 : Forces 13 101 10 [1,0,0,5,0,3,7,9,0,8,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c524c4482906922082),(3,p 0x12948629448a1082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step78996 : Forces 13 101 10 [1,0,0,5,0,3,7,0,9,8,4,2] [] Required := by
  refine priced 10001 [(385,p 0x5c941c4a0c3c72904922082),(769,p 0x4c941c420c3c62904922082),(769,p 0x4c841c420c3c629048e1882)] ?_
  decide +kernel

theorem step37542 : Forces 13 101 9 [1,0,0,5,0,3,7,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step78991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78992⟩, step78993⟩, True.intro⟩, step78994⟩, True.intro⟩, True.intro⟩, step78995⟩, step78996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16862 : Forces 13 101 8 [1,0,0,5,0,3,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step37536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37537⟩, step37538⟩, True.intro⟩, step37539⟩, True.intro⟩, True.intro⟩, step37540⟩, step37541⟩, step37542⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

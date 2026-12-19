import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45837 : Forces 13 101 9 [3,1,0,5,0,6,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step45838 : Forces 13 101 9 [3,1,8,5,0,6,7,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step45839 : Forces 13 101 9 [3,1,0,5,8,6,7,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step94040 : Forces 13 101 10 [3,1,0,5,0,6,7,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step94041 : Forces 13 101 10 [3,1,9,5,0,6,7,8,0,0,0,2] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step94042 : Forces 13 101 10 [3,1,0,5,9,6,7,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step94043 : Forces 13 101 10 [3,1,0,5,0,6,7,8,9,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step158127 : Forces 13 101 11 [3,1,0,5,0,6,7,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158128 : Forces 13 101 11 [3,1,10,5,0,6,7,8,0,9,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step158129 : Forces 13 101 11 [3,1,0,5,10,6,7,8,0,9,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158130 : Forces 13 101 11 [3,1,0,5,0,6,7,8,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step158131 : Forces 13 101 11 [3,1,0,5,0,6,7,8,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94044 : Forces 13 101 10 [3,1,0,5,0,6,7,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step158127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158128⟩, True.intro⟩, step158129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158130⟩, True.intro⟩, step158131⟩, True.intro⟩
  decide +kernel

theorem step158132 : Forces 13 101 11 [3,1,0,5,0,6,7,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step158133 : Forces 13 101 11 [3,1,10,5,0,6,7,8,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158134 : Forces 13 101 11 [3,1,0,5,10,6,7,8,0,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158135 : Forces 13 101 11 [3,1,0,5,0,6,7,8,10,0,9,2] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step158136 : Forces 13 101 11 [3,1,0,5,0,6,7,8,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94045 : Forces 13 101 10 [3,1,0,5,0,6,7,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step158132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158133⟩, True.intro⟩, step158134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158135⟩, step158136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45840 : Forces 13 101 9 [3,1,0,5,0,6,7,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step94040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94041⟩, True.intro⟩, step94042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94043⟩, step94044⟩, step94045⟩, True.intro⟩
  decide +kernel

theorem step45841 : Forces 13 101 9 [3,1,0,5,0,6,7,0,8,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step94046 : Forces 13 101 10 [3,1,0,5,0,6,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94047 : Forces 13 101 10 [3,1,9,5,0,6,7,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step94048 : Forces 13 101 10 [3,1,0,5,9,6,7,0,0,8,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4659310716830a4144a083c718838c2),(3,p 0x3262d46592d0714830941442083c718838c2),(4,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step158137 : Forces 13 101 11 [3,1,0,5,0,6,7,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158138 : Forces 13 101 11 [3,1,10,5,0,6,7,9,0,8,0,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step158139 : Forces 13 101 11 [3,1,0,5,10,6,7,9,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step158140 : Forces 13 101 11 [3,1,0,5,0,6,7,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step241509 : Forces 13 101 12 [3,1,0,5,0,6,7,9,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step241510 : Forces 13 101 12 [3,1,11,5,0,6,7,9,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step241511 : Forces 13 101 12 [3,1,0,5,11,6,7,9,0,8,10,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step241512 : Forces 13 101 12 [3,1,0,5,0,6,7,9,11,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step158141 : Forces 13 101 11 [3,1,0,5,0,6,7,9,0,8,10,2] [] Required := by
  refine splitGap ?_ step241509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241510⟩, True.intro⟩, step241511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94049 : Forces 13 101 10 [3,1,0,5,0,6,7,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step158137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158138⟩, True.intro⟩, step158139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158140⟩, True.intro⟩, step158141⟩, True.intro⟩
  decide +kernel

theorem step94050 : Forces 13 101 10 [3,1,0,5,0,6,7,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158142 : Forces 13 101 11 [3,1,0,5,0,6,7,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step158143 : Forces 13 101 11 [3,1,10,5,0,6,7,0,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step337009 : Forces 13 101 13 [3,1,0,5,10,6,7,0,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step337010 : Forces 13 101 13 [3,1,12,5,10,6,7,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337011 : Forces 13 101 13 [3,1,0,5,10,6,7,12,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step337012 : Forces 13 101 13 [3,1,0,5,10,6,7,0,12,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step241513 : Forces 13 101 12 [3,1,0,5,10,6,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step337009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337011⟩, step337012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158144 : Forces 13 101 11 [3,1,0,5,10,6,7,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step241513
  decide +kernel

theorem step158145 : Forces 13 101 11 [3,1,0,5,0,6,7,10,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step158146 : Forces 13 101 11 [3,1,0,5,0,6,7,0,10,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step94051 : Forces 13 101 10 [3,1,0,5,0,6,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step158142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158143⟩, True.intro⟩, step158144⟩, True.intro⟩, True.intro⟩, step158145⟩, step158146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45842 : Forces 13 101 9 [3,1,0,5,0,6,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step94046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94047⟩, True.intro⟩, step94048⟩, True.intro⟩, True.intro⟩, step94049⟩, step94050⟩, True.intro⟩, step94051⟩, True.intro⟩
  decide +kernel

theorem step94052 : Forces 13 101 10 [3,1,0,5,0,6,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94053 : Forces 13 101 10 [3,1,9,5,0,6,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94054 : Forces 13 101 10 [3,1,0,5,9,6,7,0,0,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x6574c941c420c24418820c2),(1666,p 0xaa64210)] ?_
  decide +kernel

theorem step241514 : Forces 13 101 12 [3,1,0,5,0,6,7,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241515 : Forces 13 101 12 [3,1,11,5,0,6,7,9,0,0,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step241516 : Forces 13 101 12 [3,1,0,5,11,6,7,9,0,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337013 : Forces 13 101 13 [3,1,0,5,0,6,7,9,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337014 : Forces 13 101 13 [3,1,12,5,0,6,7,9,11,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step337015 : Forces 13 101 13 [3,1,0,5,12,6,7,9,11,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0x64c52462902c518820c2)] ?_
  decide +kernel

theorem step337016 : Forces 13 101 13 [3,1,0,5,0,6,7,9,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step241517 : Forces 13 101 12 [3,1,0,5,0,6,7,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step337013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337014⟩, True.intro⟩, step337015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337017 : Forces 13 101 13 [3,1,0,5,0,6,7,9,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337018 : Forces 13 101 13 [3,1,12,5,0,6,7,9,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step429703 : Forces 13 101 15 [3,1,0,5,12,6,7,9,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429704 : Forces 13 101 15 [3,1,14,5,12,6,7,9,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step429705 : Forces 13 101 15 [3,1,0,5,12,6,7,9,14,11,8,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step397584 : Forces 13 101 14 [3,1,0,5,12,6,7,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step429703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337019 : Forces 13 101 13 [3,1,0,5,12,6,7,9,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step397584
  decide +kernel

theorem step337020 : Forces 13 101 13 [3,1,0,5,0,6,7,9,12,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step241518 : Forces 13 101 12 [3,1,0,5,0,6,7,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step337017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337018⟩, True.intro⟩, step337019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158147 : Forces 13 101 11 [3,1,0,5,0,6,7,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step241514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241515⟩, True.intro⟩, step241516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241517⟩, step241518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94055 : Forces 13 101 10 [3,1,0,5,0,6,7,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158147
  decide +kernel

theorem step241519 : Forces 13 101 12 [3,1,0,5,0,6,7,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241520 : Forces 13 101 12 [3,1,11,5,0,6,7,0,9,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step241521 : Forces 13 101 12 [3,1,0,5,11,6,7,0,9,0,8,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071683094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2),(128,p 0xa5284210)] ?_
  decide +kernel

theorem step337021 : Forces 13 101 13 [3,1,0,5,0,6,7,11,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337022 : Forces 13 101 13 [3,1,12,5,0,6,7,11,9,0,8,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step337023 : Forces 13 101 13 [3,1,0,5,12,6,7,11,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step337024 : Forces 13 101 13 [3,1,0,5,0,6,7,11,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step241522 : Forces 13 101 12 [3,1,0,5,0,6,7,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step337021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337022⟩, True.intro⟩, step337023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241523 : Forces 13 101 12 [3,1,0,5,0,6,7,0,9,11,8,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158148 : Forces 13 101 11 [3,1,0,5,0,6,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step241519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241520⟩, True.intro⟩, step241521⟩, True.intro⟩, True.intro⟩, step241522⟩, True.intro⟩, step241523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94056 : Forces 13 101 10 [3,1,0,5,0,6,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158148
  decide +kernel

theorem step241524 : Forces 13 101 12 [3,1,0,5,0,6,7,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step241525 : Forces 13 101 12 [3,1,11,5,0,6,7,0,0,9,8,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241526 : Forces 13 101 12 [3,1,0,5,11,6,7,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step337025 : Forces 13 101 13 [3,1,0,5,0,6,7,11,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337026 : Forces 13 101 13 [3,1,12,5,0,6,7,11,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337027 : Forces 13 101 13 [3,1,0,5,12,6,7,11,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step337028 : Forces 13 101 13 [3,1,0,5,0,6,7,11,12,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step241527 : Forces 13 101 12 [3,1,0,5,0,6,7,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step337025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337026⟩, True.intro⟩, step337027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241528 : Forces 13 101 12 [3,1,0,5,0,6,7,0,11,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158149 : Forces 13 101 11 [3,1,0,5,0,6,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step241524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241525⟩, True.intro⟩, step241526⟩, True.intro⟩, True.intro⟩, step241527⟩, step241528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94057 : Forces 13 101 10 [3,1,0,5,0,6,7,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158149
  decide +kernel

theorem step45843 : Forces 13 101 9 [3,1,0,5,0,6,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step94052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94053⟩, True.intro⟩, step94054⟩, True.intro⟩, True.intro⟩, step94055⟩, step94056⟩, step94057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20198 : Forces 13 101 8 [3,1,0,5,0,6,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step45837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45838⟩, True.intro⟩, step45839⟩, True.intro⟩, True.intro⟩, step45840⟩, step45841⟩, step45842⟩, step45843⟩, True.intro⟩
  decide +kernel

theorem step45844 : Forces 13 101 9 [3,1,0,5,0,6,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45845 : Forces 13 101 9 [3,1,8,5,0,6,0,7,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a099273111ca40a51852882942),(1,p 0xcb2c92941320e61e3148),(1,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step45846 : Forces 13 101 9 [3,1,0,5,8,6,0,7,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step94058 : Forces 13 101 10 [3,1,0,5,0,6,8,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step94059 : Forces 13 101 10 [3,1,9,5,0,6,8,7,0,0,0,2] [] Required := by
  refine collision 1 4 6 8 15 ?_
  decide +kernel

theorem step94060 : Forces 13 101 10 [3,1,0,5,9,6,8,7,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step94061 : Forces 13 101 10 [3,1,0,5,0,6,8,7,9,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x1964c524629029472241482c518828c2),(227,p 0xcb2629229481e39482c518820c2),(227,p 0xcb2629229481e394824418820c2),(455,p 0x6592d491a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step158150 : Forces 13 101 11 [3,1,0,5,0,6,8,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158151 : Forces 13 101 11 [3,1,10,5,0,6,8,7,0,9,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step158152 : Forces 13 101 11 [3,1,0,5,10,6,8,7,0,9,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158153 : Forces 13 101 11 [3,1,0,5,0,6,8,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step158154 : Forces 13 101 11 [3,1,0,5,0,6,8,7,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94062 : Forces 13 101 10 [3,1,0,5,0,6,8,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step158150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158151⟩, True.intro⟩, step158152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158153⟩, True.intro⟩, step158154⟩, True.intro⟩
  decide +kernel

theorem step158155 : Forces 13 101 11 [3,1,0,5,0,6,8,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step158156 : Forces 13 101 11 [3,1,10,5,0,6,8,7,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158157 : Forces 13 101 11 [3,1,0,5,10,6,8,7,0,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step158158 : Forces 13 101 11 [3,1,0,5,0,6,8,7,10,0,9,2] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step158159 : Forces 13 101 11 [3,1,0,5,0,6,8,7,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step94063 : Forces 13 101 10 [3,1,0,5,0,6,8,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step158155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158156⟩, True.intro⟩, step158157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158158⟩, step158159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45847 : Forces 13 101 9 [3,1,0,5,0,6,8,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step94058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94059⟩, True.intro⟩, step94060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94061⟩, step94062⟩, step94063⟩, True.intro⟩
  decide +kernel

theorem step94064 : Forces 13 101 10 [3,1,0,5,0,6,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94065 : Forces 13 101 10 [3,1,9,5,0,6,0,7,8,0,0,2] [] Required := by
  refine collision 1 4 7 9 15 ?_
  decide +kernel

theorem step94066 : Forces 13 101 10 [3,1,0,5,9,6,0,7,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step94067 : Forces 13 101 10 [3,1,0,5,0,6,9,7,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step94068 : Forces 13 101 10 [3,1,0,5,0,6,0,7,8,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step158160 : Forces 13 101 11 [3,1,0,5,0,6,0,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158161 : Forces 13 101 11 [3,1,10,5,0,6,0,7,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158162 : Forces 13 101 11 [3,1,0,5,10,6,0,7,8,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step158163 : Forces 13 101 11 [3,1,0,5,0,6,10,7,8,0,9,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5246290294722414834618830c2),(833,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step158164 : Forces 13 101 11 [3,1,0,5,0,6,0,7,8,10,9,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step94069 : Forces 13 101 10 [3,1,0,5,0,6,0,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step158160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158161⟩, True.intro⟩, step158162⟩, True.intro⟩, step158163⟩, True.intro⟩, True.intro⟩, step158164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45848 : Forces 13 101 9 [3,1,0,5,0,6,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step94064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94065⟩, True.intro⟩, step94066⟩, True.intro⟩, step94067⟩, True.intro⟩, True.intro⟩, step94068⟩, step94069⟩, True.intro⟩
  decide +kernel

theorem step94070 : Forces 13 101 10 [3,1,0,5,0,6,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94071 : Forces 13 101 10 [3,1,9,5,0,6,0,7,0,8,0,2] [] Required := by
  refine priced 9999 [(251,p 0x3262d464c4a0a92731118a40c51862882942),(171,p 0x3262d464c4a0992731118a40c51862882942),(251,p 0x3262d464a4a0990730f14a40a51852882942),(164,p 0x19316a324a504c839878a520528c2944),(178,p 0x64c5a8a92941320e61e2948),(105,p 0x64c5a8a92941120e61a2948),(171,p 0x19316a2a4a50448398314a),(181,p 0x19316a2a4a50447398314a),(101,p 0x19316a264a50447398314a),(4,p 0x64c5a84a52447398314a),(177,p 0x64b5a84a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step94072 : Forces 13 101 10 [3,1,0,5,9,6,0,7,0,8,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step158165 : Forces 13 101 11 [3,1,0,5,0,6,9,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158166 : Forces 13 101 11 [3,1,10,5,0,6,9,7,0,8,0,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step158167 : Forces 13 101 11 [3,1,0,5,10,6,9,7,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step158168 : Forces 13 101 11 [3,1,0,5,0,6,9,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step241529 : Forces 13 101 12 [3,1,0,5,0,6,9,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step241530 : Forces 13 101 12 [3,1,11,5,0,6,9,7,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step241531 : Forces 13 101 12 [3,1,0,5,11,6,9,7,0,8,10,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step241532 : Forces 13 101 12 [3,1,0,5,0,6,9,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step158169 : Forces 13 101 11 [3,1,0,5,0,6,9,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step241529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241530⟩, True.intro⟩, step241531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94073 : Forces 13 101 10 [3,1,0,5,0,6,9,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step158165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158166⟩, True.intro⟩, step158167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158168⟩, True.intro⟩, step158169⟩, True.intro⟩
  decide +kernel

theorem step94074 : Forces 13 101 10 [3,1,0,5,0,6,0,7,9,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step158170 : Forces 13 101 11 [3,1,0,5,0,6,0,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158171 : Forces 13 101 11 [3,1,10,5,0,6,0,7,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158172 : Forces 13 101 11 [3,1,0,5,10,6,0,7,0,8,9,2] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step158173 : Forces 13 101 11 [3,1,0,5,0,6,10,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step158174 : Forces 13 101 11 [3,1,0,5,0,6,0,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step94075 : Forces 13 101 10 [3,1,0,5,0,6,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step158170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158171⟩, True.intro⟩, step158172⟩, True.intro⟩, step158173⟩, True.intro⟩, step158174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45849 : Forces 13 101 9 [3,1,0,5,0,6,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step94070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94071⟩, True.intro⟩, step94072⟩, True.intro⟩, step94073⟩, True.intro⟩, step94074⟩, True.intro⟩, step94075⟩, True.intro⟩
  decide +kernel

theorem step94076 : Forces 13 101 10 [3,1,0,5,0,6,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94077 : Forces 13 101 10 [3,1,9,5,0,6,0,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94078 : Forces 13 101 10 [3,1,0,5,9,6,0,7,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step241533 : Forces 13 101 12 [3,1,0,5,0,6,9,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241534 : Forces 13 101 12 [3,1,11,5,0,6,9,7,0,0,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step241535 : Forces 13 101 12 [3,1,0,5,11,6,9,7,0,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337029 : Forces 13 101 13 [3,1,0,5,0,6,9,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337030 : Forces 13 101 13 [3,1,12,5,0,6,9,7,11,0,8,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337031 : Forces 13 101 13 [3,1,0,5,12,6,9,7,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step337032 : Forces 13 101 13 [3,1,0,5,0,6,9,7,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step241536 : Forces 13 101 12 [3,1,0,5,0,6,9,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step337029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337030⟩, True.intro⟩, step337031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337033 : Forces 13 101 13 [3,1,0,5,0,6,9,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337034 : Forces 13 101 13 [3,1,12,5,0,6,9,7,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step337035 : Forces 13 101 13 [3,1,0,5,12,6,9,7,0,11,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step337036 : Forces 13 101 13 [3,1,0,5,0,6,9,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step241537 : Forces 13 101 12 [3,1,0,5,0,6,9,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step337033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337034⟩, True.intro⟩, step337035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158175 : Forces 13 101 11 [3,1,0,5,0,6,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step241533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241534⟩, True.intro⟩, step241535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241536⟩, step241537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94079 : Forces 13 101 10 [3,1,0,5,0,6,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158175
  decide +kernel

theorem step241538 : Forces 13 101 12 [3,1,0,5,0,6,0,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241539 : Forces 13 101 12 [3,1,11,5,0,6,0,7,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step241540 : Forces 13 101 12 [3,1,0,5,11,6,0,7,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337037 : Forces 13 101 13 [3,1,0,5,0,6,11,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337038 : Forces 13 101 13 [3,1,12,5,0,6,11,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step337039 : Forces 13 101 13 [3,1,0,5,12,6,11,7,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step337040 : Forces 13 101 13 [3,1,0,5,0,6,11,7,9,12,8,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step241541 : Forces 13 101 12 [3,1,0,5,0,6,11,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step337037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337038⟩, True.intro⟩, step337039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337041 : Forces 13 101 13 [3,1,0,5,0,6,0,7,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337042 : Forces 13 101 13 [3,1,12,5,0,6,0,7,9,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step337043 : Forces 13 101 13 [3,1,0,5,12,6,0,7,9,11,8,2] [] Required := by
  refine priced 11 [(1,p 0xa92730839441c834618828c2)] ?_
  decide +kernel

theorem step337044 : Forces 13 101 13 [3,1,0,5,0,6,12,7,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step241542 : Forces 13 101 12 [3,1,0,5,0,6,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step337041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337042⟩, True.intro⟩, step337043⟩, True.intro⟩, step337044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158176 : Forces 13 101 11 [3,1,0,5,0,6,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step241538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241539⟩, True.intro⟩, step241540⟩, True.intro⟩, step241541⟩, True.intro⟩, True.intro⟩, step241542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94080 : Forces 13 101 10 [3,1,0,5,0,6,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158176
  decide +kernel

theorem step241543 : Forces 13 101 12 [3,1,0,5,0,6,0,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241544 : Forces 13 101 12 [3,1,11,5,0,6,0,7,0,9,8,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241545 : Forces 13 101 12 [3,1,0,5,11,6,0,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step241546 : Forces 13 101 12 [3,1,0,5,0,6,11,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step337045 : Forces 13 101 13 [3,1,0,5,0,6,0,7,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337046 : Forces 13 101 13 [3,1,12,5,0,6,0,7,11,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337047 : Forces 13 101 13 [3,1,0,5,12,6,0,7,11,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step337048 : Forces 13 101 13 [3,1,0,5,0,6,12,7,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step241547 : Forces 13 101 12 [3,1,0,5,0,6,0,7,11,9,8,2] [] Required := by
  refine splitGap ?_ step337045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337046⟩, True.intro⟩, step337047⟩, True.intro⟩, step337048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158177 : Forces 13 101 11 [3,1,0,5,0,6,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step241543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241544⟩, True.intro⟩, step241545⟩, True.intro⟩, step241546⟩, True.intro⟩, step241547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94081 : Forces 13 101 10 [3,1,0,5,0,6,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158177
  decide +kernel

theorem step45850 : Forces 13 101 9 [3,1,0,5,0,6,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step94076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94077⟩, True.intro⟩, step94078⟩, True.intro⟩, step94079⟩, True.intro⟩, step94080⟩, step94081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20199 : Forces 13 101 8 [3,1,0,5,0,6,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step45844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45845⟩, True.intro⟩, step45846⟩, True.intro⟩, step45847⟩, True.intro⟩, step45848⟩, step45849⟩, step45850⟩, True.intro⟩
  decide +kernel

theorem step45851 : Forces 13 101 9 [3,1,0,5,0,6,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45852 : Forces 13 101 9 [3,1,8,5,0,6,0,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65931493299273111ca40a51852882942),(1,p 0xcb262924d320e61e3148),(1,p 0x3262944d11ce61a2948)] ?_
  decide +kernel

theorem step45853 : Forces 13 101 9 [3,1,0,5,8,6,0,0,7,0,0,2] [] Required := by
  refine priced 9998 [(500,p 0x659314932a94730939441c834618830c2),(333,p 0x65931492e992730839439c834618830c2),(500,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step45854 : Forces 13 101 9 [3,1,0,5,0,6,8,0,7,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step45855 : Forces 13 101 9 [3,1,0,5,0,6,0,8,7,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step45856 : Forces 13 101 9 [3,1,0,5,0,6,0,0,7,8,0,2] [] Required := by
  refine priced 10000 [(435,p 0x64c5a862d265524e622394834618828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step94082 : Forces 13 101 10 [3,1,0,5,0,6,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94083 : Forces 13 101 10 [3,1,9,5,0,6,0,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94084 : Forces 13 101 10 [3,1,0,5,9,6,0,0,7,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839441c834618830c2),(834,p 0xa52839ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step241548 : Forces 13 101 12 [3,1,0,5,0,6,9,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241549 : Forces 13 101 12 [3,1,11,5,0,6,9,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step337049 : Forces 13 101 13 [3,1,0,5,11,6,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337050 : Forces 13 101 13 [3,1,12,5,11,6,9,0,7,0,8,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step337051 : Forces 13 101 13 [3,1,0,5,11,6,9,12,7,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step337052 : Forces 13 101 13 [3,1,0,5,11,6,9,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step241550 : Forces 13 101 12 [3,1,0,5,11,6,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step337049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337051⟩, True.intro⟩, step337052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337053 : Forces 13 101 13 [3,1,0,5,0,6,9,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337054 : Forces 13 101 13 [3,1,12,5,0,6,9,11,7,0,8,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337055 : Forces 13 101 13 [3,1,0,5,12,6,9,11,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step337056 : Forces 13 101 13 [3,1,0,5,0,6,9,11,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step241551 : Forces 13 101 12 [3,1,0,5,0,6,9,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step337053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337054⟩, True.intro⟩, step337055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241552 : Forces 13 101 12 [3,1,0,5,0,6,9,0,7,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step158178 : Forces 13 101 11 [3,1,0,5,0,6,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step241548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241549⟩, True.intro⟩, step241550⟩, True.intro⟩, True.intro⟩, step241551⟩, True.intro⟩, step241552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94085 : Forces 13 101 10 [3,1,0,5,0,6,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158178
  decide +kernel

theorem step241553 : Forces 13 101 12 [3,1,0,5,0,6,0,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241554 : Forces 13 101 12 [3,1,11,5,0,6,0,9,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step241555 : Forces 13 101 12 [3,1,0,5,11,6,0,9,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337057 : Forces 13 101 13 [3,1,0,5,0,6,11,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337058 : Forces 13 101 13 [3,1,12,5,0,6,11,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step337059 : Forces 13 101 13 [3,1,0,5,12,6,11,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step337060 : Forces 13 101 13 [3,1,0,5,0,6,11,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step241556 : Forces 13 101 12 [3,1,0,5,0,6,11,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step337057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337058⟩, True.intro⟩, step337059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337061 : Forces 13 101 13 [3,1,0,5,0,6,0,9,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337062 : Forces 13 101 13 [3,1,12,5,0,6,0,9,7,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step337063 : Forces 13 101 13 [3,1,0,5,12,6,0,9,7,11,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step337064 : Forces 13 101 13 [3,1,0,5,0,6,12,9,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step241557 : Forces 13 101 12 [3,1,0,5,0,6,0,9,7,11,8,2] [] Required := by
  refine splitGap ?_ step337061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337062⟩, True.intro⟩, step337063⟩, True.intro⟩, step337064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158179 : Forces 13 101 11 [3,1,0,5,0,6,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step241553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241554⟩, True.intro⟩, step241555⟩, True.intro⟩, step241556⟩, True.intro⟩, True.intro⟩, step241557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94086 : Forces 13 101 10 [3,1,0,5,0,6,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158179
  decide +kernel

theorem step241558 : Forces 13 101 12 [3,1,0,5,0,6,0,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241559 : Forces 13 101 12 [3,1,11,5,0,6,0,0,7,9,8,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241560 : Forces 13 101 12 [3,1,0,5,11,6,0,0,7,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step241561 : Forces 13 101 12 [3,1,0,5,0,6,11,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step241562 : Forces 13 101 12 [3,1,0,5,0,6,0,11,7,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158180 : Forces 13 101 11 [3,1,0,5,0,6,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step241558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241559⟩, True.intro⟩, step241560⟩, True.intro⟩, step241561⟩, step241562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94087 : Forces 13 101 10 [3,1,0,5,0,6,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158180
  decide +kernel

theorem step45857 : Forces 13 101 9 [3,1,0,5,0,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step94082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94083⟩, True.intro⟩, step94084⟩, True.intro⟩, step94085⟩, step94086⟩, True.intro⟩, step94087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20200 : Forces 13 101 8 [3,1,0,5,0,6,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step45851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45852⟩, True.intro⟩, step45853⟩, True.intro⟩, step45854⟩, step45855⟩, True.intro⟩, step45856⟩, step45857⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42851 : Forces 13 101 9 [1,0,0,6,0,7,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step151548 : Forces 13 101 11 [1,8,0,6,0,7,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step325884 : Forces 13 101 13 [1,8,10,6,0,7,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step325885 : Forces 13 101 13 [1,8,10,6,12,7,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step325886 : Forces 13 101 13 [1,8,10,6,0,7,4,12,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step392177 : Forces 13 101 14 [1,8,10,6,0,7,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392178 : Forces 13 101 14 [1,8,10,6,13,7,4,0,12,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step392179 : Forces 13 101 14 [1,8,10,6,0,7,4,13,12,0,3,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step392180 : Forces 13 101 14 [1,8,10,6,0,7,4,0,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step325887 : Forces 13 101 13 [1,8,10,6,0,7,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392178⟩, True.intro⟩, True.intro⟩, step392179⟩, True.intro⟩, step392180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325888 : Forces 13 101 13 [1,8,10,6,0,7,4,0,0,12,3,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x1344841c294a)] ?_
  decide +kernel

theorem step231509 : Forces 13 101 12 [1,8,10,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step325884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325885⟩, True.intro⟩, True.intro⟩, step325886⟩, step325887⟩, step325888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151549 : Forces 13 101 11 [1,8,10,6,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231509
  decide +kernel

theorem step325889 : Forces 13 101 13 [1,8,0,6,10,7,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step325890 : Forces 13 101 13 [1,8,12,6,10,7,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step325891 : Forces 13 101 13 [1,8,0,6,10,7,4,12,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step392181 : Forces 13 101 14 [1,8,0,6,10,7,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392182 : Forces 13 101 14 [1,8,13,6,10,7,4,0,12,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step392183 : Forces 13 101 14 [1,8,0,6,10,7,4,13,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step392184 : Forces 13 101 14 [1,8,0,6,10,7,4,0,12,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step325892 : Forces 13 101 13 [1,8,0,6,10,7,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392183⟩, True.intro⟩, step392184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325893 : Forces 13 101 13 [1,8,0,6,10,7,4,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231510 : Forces 13 101 12 [1,8,0,6,10,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step325889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325891⟩, step325892⟩, step325893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151550 : Forces 13 101 11 [1,8,0,6,10,7,4,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231510
  decide +kernel

theorem step325894 : Forces 13 101 13 [1,8,0,6,0,7,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step325895 : Forces 13 101 13 [1,8,12,6,0,7,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step392185 : Forces 13 101 14 [1,8,0,6,12,7,4,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392186 : Forces 13 101 14 [1,8,13,6,12,7,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step392187 : Forces 13 101 14 [1,8,0,6,12,7,4,10,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step392188 : Forces 13 101 14 [1,8,0,6,12,7,4,10,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325896 : Forces 13 101 13 [1,8,0,6,12,7,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step392185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392187⟩, step392188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392189 : Forces 13 101 14 [1,8,0,6,0,7,4,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392190 : Forces 13 101 14 [1,8,13,6,0,7,4,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step392191 : Forces 13 101 14 [1,8,0,6,13,7,4,10,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step442564 : Forces 13 101 16 [1,8,0,6,0,7,4,10,12,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442565 : Forces 13 101 16 [1,8,15,6,0,7,4,10,12,13,3,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step442566 : Forces 13 101 16 [1,8,0,6,15,7,4,10,12,13,3,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step427132 : Forces 13 101 15 [1,8,0,6,0,7,4,10,12,13,3,2] [] Required := by
  refine splitGap ?_ step442564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442565⟩, True.intro⟩, step442566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392192 : Forces 13 101 14 [1,8,0,6,0,7,4,10,12,13,3,2] [] Required := by
  refine advance 6 8 ?_ step427132
  decide +kernel

theorem step325897 : Forces 13 101 13 [1,8,0,6,0,7,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step392189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392190⟩, True.intro⟩, step392191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392193 : Forces 13 101 14 [1,8,0,6,0,7,4,10,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step392194 : Forces 13 101 14 [1,8,13,6,0,7,4,10,0,12,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step448711 : Forces 13 101 17 [1,8,0,6,13,7,4,10,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448712 : Forces 13 101 17 [1,8,16,6,13,7,4,10,0,12,3,2] [] Required := by
  refine collision 1 3 4 7 24 ?_
  decide +kernel

theorem step448713 : Forces 13 101 17 [1,8,0,6,13,7,4,10,16,12,3,2] [] Required := by
  refine collision 3 6 7 9 26 ?_
  decide +kernel

theorem step442567 : Forces 13 101 16 [1,8,0,6,13,7,4,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step448711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427133 : Forces 13 101 15 [1,8,0,6,13,7,4,10,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442567
  decide +kernel

theorem step392195 : Forces 13 101 14 [1,8,0,6,13,7,4,10,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step427133
  decide +kernel

theorem step448714 : Forces 13 101 17 [1,8,0,6,0,7,4,10,13,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step448715 : Forces 13 101 17 [1,8,16,6,0,7,4,10,13,12,3,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step448716 : Forces 13 101 17 [1,8,0,6,16,7,4,10,13,12,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step442568 : Forces 13 101 16 [1,8,0,6,0,7,4,10,13,12,3,2] [] Required := by
  refine splitGap ?_ step448714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448715⟩, True.intro⟩, step448716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427134 : Forces 13 101 15 [1,8,0,6,0,7,4,10,13,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442568
  decide +kernel

theorem step392196 : Forces 13 101 14 [1,8,0,6,0,7,4,10,13,12,3,2] [] Required := by
  refine advance 6 8 ?_ step427134
  decide +kernel

theorem step325898 : Forces 13 101 13 [1,8,0,6,0,7,4,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step392193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392194⟩, True.intro⟩, step392195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231511 : Forces 13 101 12 [1,8,0,6,0,7,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325895⟩, True.intro⟩, step325896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325897⟩, step325898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151551 : Forces 13 101 11 [1,8,0,6,0,7,4,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231511
  decide +kernel

theorem step325899 : Forces 13 101 13 [1,8,0,6,0,7,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step392197 : Forces 13 101 14 [1,8,12,6,0,7,4,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392198 : Forces 13 101 14 [1,8,12,6,13,7,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step392199 : Forces 13 101 14 [1,8,12,6,0,7,4,13,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step392200 : Forces 13 101 14 [1,8,12,6,0,7,4,0,10,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325900 : Forces 13 101 13 [1,8,12,6,0,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step392197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392198⟩, True.intro⟩, True.intro⟩, step392199⟩, True.intro⟩, step392200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392201 : Forces 13 101 14 [1,8,0,6,12,7,4,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392202 : Forces 13 101 14 [1,8,13,6,12,7,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step392203 : Forces 13 101 14 [1,8,0,6,12,7,4,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step392204 : Forces 13 101 14 [1,8,0,6,12,7,4,0,10,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325901 : Forces 13 101 13 [1,8,0,6,12,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step392201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392203⟩, True.intro⟩, step392204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392205 : Forces 13 101 14 [1,8,0,6,0,7,4,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392206 : Forces 13 101 14 [1,8,13,6,0,7,4,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step392207 : Forces 13 101 14 [1,8,0,6,13,7,4,12,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step392208 : Forces 13 101 14 [1,8,0,6,0,7,4,12,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step325902 : Forces 13 101 13 [1,8,0,6,0,7,4,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step392205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392206⟩, True.intro⟩, step392207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392209 : Forces 13 101 14 [1,8,0,6,0,7,4,0,10,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step392210 : Forces 13 101 14 [1,8,13,6,0,7,4,0,10,12,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step427135 : Forces 13 101 15 [1,8,0,6,13,7,4,0,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step427136 : Forces 13 101 15 [1,8,14,6,13,7,4,0,10,12,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step427137 : Forces 13 101 15 [1,8,0,6,13,7,4,14,10,12,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step392211 : Forces 13 101 14 [1,8,0,6,13,7,4,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step427135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392212 : Forces 13 101 14 [1,8,0,6,0,7,4,13,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step325903 : Forces 13 101 13 [1,8,0,6,0,7,4,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step392209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392210⟩, True.intro⟩, step392211⟩, True.intro⟩, True.intro⟩, step392212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231512 : Forces 13 101 12 [1,8,0,6,0,7,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325900⟩, True.intro⟩, step325901⟩, True.intro⟩, True.intro⟩, step325902⟩, True.intro⟩, step325903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151552 : Forces 13 101 11 [1,8,0,6,0,7,4,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231512
  decide +kernel

theorem step325904 : Forces 13 101 13 [1,8,0,6,0,7,4,0,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step427138 : Forces 13 101 15 [1,8,12,6,0,7,4,0,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step427139 : Forces 13 101 15 [1,8,12,6,14,7,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step427140 : Forces 13 101 15 [1,8,12,6,0,7,4,14,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step427141 : Forces 13 101 15 [1,8,12,6,0,7,4,0,14,10,3,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step392213 : Forces 13 101 14 [1,8,12,6,0,7,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step427138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427139⟩, True.intro⟩, True.intro⟩, step427140⟩, step427141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325905 : Forces 13 101 13 [1,8,12,6,0,7,4,0,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step392213
  decide +kernel

theorem step427142 : Forces 13 101 15 [1,8,0,6,12,7,4,0,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step427143 : Forces 13 101 15 [1,8,14,6,12,7,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step427144 : Forces 13 101 15 [1,8,0,6,12,7,4,14,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step427145 : Forces 13 101 15 [1,8,0,6,12,7,4,0,14,10,3,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step392214 : Forces 13 101 14 [1,8,0,6,12,7,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step427142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427144⟩, step427145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325906 : Forces 13 101 13 [1,8,0,6,12,7,4,0,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step392214
  decide +kernel

theorem step325907 : Forces 13 101 13 [1,8,0,6,0,7,4,12,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step427146 : Forces 13 101 15 [1,8,0,6,0,7,4,0,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step427147 : Forces 13 101 15 [1,8,14,6,0,7,4,0,12,10,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step427148 : Forces 13 101 15 [1,8,0,6,14,7,4,0,12,10,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step427149 : Forces 13 101 15 [1,8,0,6,0,7,4,14,12,10,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step392215 : Forces 13 101 14 [1,8,0,6,0,7,4,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step427146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427147⟩, True.intro⟩, step427148⟩, True.intro⟩, True.intro⟩, step427149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325908 : Forces 13 101 13 [1,8,0,6,0,7,4,0,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step392215
  decide +kernel

theorem step231513 : Forces 13 101 12 [1,8,0,6,0,7,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step325904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325905⟩, True.intro⟩, step325906⟩, True.intro⟩, True.intro⟩, step325907⟩, step325908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151553 : Forces 13 101 11 [1,8,0,6,0,7,4,0,0,10,3,2] [] Required := by
  refine advance 5 7 ?_ step231513
  decide +kernel

theorem step88946 : Forces 13 101 10 [1,8,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151549⟩, True.intro⟩, step151550⟩, True.intro⟩, True.intro⟩, step151551⟩, step151552⟩, step151553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42852 : Forces 13 101 9 [1,8,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88946
  decide +kernel

theorem step88947 : Forces 13 101 10 [1,0,8,6,0,7,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step325909 : Forces 13 101 13 [1,9,8,6,0,7,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step325910 : Forces 13 101 13 [1,9,8,6,12,7,4,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step325911 : Forces 13 101 13 [1,9,8,6,0,7,4,12,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step392216 : Forces 13 101 14 [1,9,8,6,0,7,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392217 : Forces 13 101 14 [1,9,8,6,13,7,4,0,12,0,3,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step392218 : Forces 13 101 14 [1,9,8,6,0,7,4,13,12,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step392219 : Forces 13 101 14 [1,9,8,6,0,7,4,0,12,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step325912 : Forces 13 101 13 [1,9,8,6,0,7,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392217⟩, True.intro⟩, True.intro⟩, step392218⟩, True.intro⟩, step392219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325913 : Forces 13 101 13 [1,9,8,6,0,7,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step231514 : Forces 13 101 12 [1,9,8,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step325909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325910⟩, True.intro⟩, True.intro⟩, step325911⟩, step325912⟩, step325913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151554 : Forces 13 101 11 [1,9,8,6,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231514
  decide +kernel

theorem step88948 : Forces 13 101 10 [1,9,8,6,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151554
  decide +kernel

theorem step88949 : Forces 13 101 10 [1,0,8,6,9,7,4,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step151555 : Forces 13 101 11 [1,0,8,6,0,7,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step151556 : Forces 13 101 11 [1,10,8,6,0,7,4,9,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151557 : Forces 13 101 11 [1,0,8,6,10,7,4,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step151558 : Forces 13 101 11 [1,0,8,6,0,7,4,9,10,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0xc98a48c520628e29462641481ca3162882),(527,p 0xc98a48f18a4122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step151559 : Forces 13 101 11 [1,0,8,6,0,7,4,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step88950 : Forces 13 101 10 [1,0,8,6,0,7,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step151555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151556⟩, True.intro⟩, True.intro⟩, step151557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151558⟩, step151559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88951 : Forces 13 101 10 [1,0,8,6,0,7,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step88952 : Forces 13 101 10 [1,0,8,6,0,7,4,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42853 : Forces 13 101 9 [1,0,8,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88948⟩, True.intro⟩, True.intro⟩, step88949⟩, True.intro⟩, True.intro⟩, step88950⟩, step88951⟩, step88952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42854 : Forces 13 101 9 [1,0,0,6,8,7,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step88953 : Forces 13 101 10 [1,0,0,6,0,7,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step392220 : Forces 13 101 14 [1,9,0,6,0,7,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step392221 : Forces 13 101 14 [1,9,13,6,0,7,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step392222 : Forces 13 101 14 [1,9,0,6,13,7,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step427150 : Forces 13 101 15 [1,9,0,6,0,7,4,8,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step442569 : Forces 13 101 16 [1,9,14,6,0,7,4,8,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442570 : Forces 13 101 16 [1,9,14,6,15,7,4,8,13,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step442571 : Forces 13 101 16 [1,9,14,6,0,7,4,8,13,15,3,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step427151 : Forces 13 101 15 [1,9,14,6,0,7,4,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step442569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427152 : Forces 13 101 15 [1,9,0,6,14,7,4,8,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step427153 : Forces 13 101 15 [1,9,0,6,0,7,4,8,13,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step392223 : Forces 13 101 14 [1,9,0,6,0,7,4,8,13,0,3,2] [] Required := by
  refine splitGap ?_ step427150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427151⟩, True.intro⟩, step427152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427154 : Forces 13 101 15 [1,9,0,6,0,7,4,8,0,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step442572 : Forces 13 101 16 [1,9,14,6,0,7,4,8,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step450389 : Forces 13 101 18 [1,9,14,6,15,7,4,8,0,13,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450390 : Forces 13 101 18 [1,9,14,6,15,7,4,8,17,13,3,2] [] Required := by
  refine collision 2 5 8 12 35 ?_
  decide +kernel

theorem step448717 : Forces 13 101 17 [1,9,14,6,15,7,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step450389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442573 : Forces 13 101 16 [1,9,14,6,15,7,4,8,0,13,3,2] [] Required := by
  refine advance 9 11 ?_ step448717
  decide +kernel

theorem step442574 : Forces 13 101 16 [1,9,14,6,0,7,4,8,15,13,3,2] [] Required := by
  refine collision 1 3 7 9 23 ?_
  decide +kernel

theorem step427155 : Forces 13 101 15 [1,9,14,6,0,7,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step442572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442575 : Forces 13 101 16 [1,9,0,6,14,7,4,8,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442576 : Forces 13 101 16 [1,9,15,6,14,7,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 4 7 25 ?_
  decide +kernel

theorem step442577 : Forces 13 101 16 [1,9,0,6,14,7,4,8,15,13,3,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step427156 : Forces 13 101 15 [1,9,0,6,14,7,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step442575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442578 : Forces 13 101 16 [1,9,0,6,0,7,4,8,14,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442579 : Forces 13 101 16 [1,9,15,6,0,7,4,8,14,13,3,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step442580 : Forces 13 101 16 [1,9,0,6,15,7,4,8,14,13,3,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step427157 : Forces 13 101 15 [1,9,0,6,0,7,4,8,14,13,3,2] [] Required := by
  refine splitGap ?_ step442578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442579⟩, True.intro⟩, step442580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392224 : Forces 13 101 14 [1,9,0,6,0,7,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step427154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427155⟩, True.intro⟩, step427156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325914 : Forces 13 101 13 [1,9,0,6,0,7,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step392220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392221⟩, True.intro⟩, step392222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392223⟩, step392224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231515 : Forces 13 101 12 [1,9,0,6,0,7,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325914
  decide +kernel

theorem step151560 : Forces 13 101 11 [1,9,0,6,0,7,4,8,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231515
  decide +kernel

theorem step88954 : Forces 13 101 10 [1,9,0,6,0,7,4,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151560
  decide +kernel

theorem step151561 : Forces 13 101 11 [1,0,9,6,0,7,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step151562 : Forces 13 101 11 [1,10,9,6,0,7,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step151563 : Forces 13 101 11 [1,0,9,6,10,7,4,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step151564 : Forces 13 101 11 [1,0,9,6,0,7,4,8,10,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0xc98a48c520628e29462641481ca3162882),(527,p 0xc98a48f18a4122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step151565 : Forces 13 101 11 [1,0,9,6,0,7,4,8,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88955 : Forces 13 101 10 [1,0,9,6,0,7,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151562⟩, True.intro⟩, True.intro⟩, step151563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151564⟩, step151565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88956 : Forces 13 101 10 [1,0,0,6,9,7,4,8,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step88957 : Forces 13 101 10 [1,0,0,6,0,7,4,8,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88958 : Forces 13 101 10 [1,0,0,6,0,7,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42855 : Forces 13 101 9 [1,0,0,6,0,7,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88954⟩, step88955⟩, True.intro⟩, step88956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88957⟩, step88958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88959 : Forces 13 101 10 [1,0,0,6,0,7,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step325915 : Forces 13 101 13 [1,9,0,6,0,7,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step392225 : Forces 13 101 14 [1,9,12,6,0,7,4,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392226 : Forces 13 101 14 [1,9,12,6,13,7,4,0,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c),(1,p 0x3252924c941c420c)] ?_
  decide +kernel

theorem step392227 : Forces 13 101 14 [1,9,12,6,0,7,4,13,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step392228 : Forces 13 101 14 [1,9,12,6,0,7,4,0,8,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step325916 : Forces 13 101 13 [1,9,12,6,0,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step392225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392226⟩, True.intro⟩, True.intro⟩, step392227⟩, True.intro⟩, step392228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392229 : Forces 13 101 14 [1,9,0,6,12,7,4,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392230 : Forces 13 101 14 [1,9,13,6,12,7,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step392231 : Forces 13 101 14 [1,9,0,6,12,7,4,13,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step392232 : Forces 13 101 14 [1,9,0,6,12,7,4,0,8,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step325917 : Forces 13 101 13 [1,9,0,6,12,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step392229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392231⟩, True.intro⟩, step392232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392233 : Forces 13 101 14 [1,9,0,6,0,7,4,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392234 : Forces 13 101 14 [1,9,13,6,0,7,4,12,8,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step392235 : Forces 13 101 14 [1,9,0,6,13,7,4,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step392236 : Forces 13 101 14 [1,9,0,6,0,7,4,12,8,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step325918 : Forces 13 101 13 [1,9,0,6,0,7,4,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step392233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392234⟩, True.intro⟩, step392235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392237 : Forces 13 101 14 [1,9,0,6,0,7,4,0,8,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step392238 : Forces 13 101 14 [1,9,13,6,0,7,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step392239 : Forces 13 101 14 [1,9,0,6,13,7,4,0,8,12,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step392240 : Forces 13 101 14 [1,9,0,6,0,7,4,13,8,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step325919 : Forces 13 101 13 [1,9,0,6,0,7,4,0,8,12,3,2] [] Required := by
  refine splitGap ?_ step392237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392238⟩, True.intro⟩, step392239⟩, True.intro⟩, True.intro⟩, step392240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231516 : Forces 13 101 12 [1,9,0,6,0,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325916⟩, True.intro⟩, step325917⟩, True.intro⟩, True.intro⟩, step325918⟩, True.intro⟩, step325919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151566 : Forces 13 101 11 [1,9,0,6,0,7,4,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step231516
  decide +kernel

theorem step88960 : Forces 13 101 10 [1,9,0,6,0,7,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151566
  decide +kernel

theorem step88961 : Forces 13 101 10 [1,0,9,6,0,7,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step88962 : Forces 13 101 10 [1,0,0,6,9,7,4,0,8,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step88963 : Forces 13 101 10 [1,0,0,6,0,7,4,9,8,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88964 : Forces 13 101 10 [1,0,0,6,0,7,4,0,8,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3c62904922082),(1,p 0x4c941c420c3c629048e1882)] ?_
  decide +kernel

theorem step42856 : Forces 13 101 9 [1,0,0,6,0,7,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88960⟩, step88961⟩, True.intro⟩, step88962⟩, True.intro⟩, True.intro⟩, step88963⟩, True.intro⟩, step88964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42857 : Forces 13 101 9 [1,0,0,6,0,7,4,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step19257 : Forces 13 101 8 [1,0,0,6,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42852⟩, step42853⟩, True.intro⟩, step42854⟩, True.intro⟩, True.intro⟩, step42855⟩, step42856⟩, step42857⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step77866 : Forces 13 101 10 [1,4,0,0,0,3,7,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step77867 : Forces 13 101 10 [1,4,9,0,0,3,7,0,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x55321081a2108),(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step215067 : Forces 13 101 12 [1,4,0,9,0,3,7,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step307807 : Forces 13 101 13 [1,4,11,9,0,3,7,0,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step307808 : Forces 13 101 13 [1,4,11,9,12,3,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step307809 : Forces 13 101 13 [1,4,11,9,0,3,7,12,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x65525281e2948)] ?_
  decide +kernel

theorem step380187 : Forces 13 101 14 [1,4,11,9,0,3,7,0,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380188 : Forces 13 101 14 [1,4,11,9,13,3,7,0,12,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380189 : Forces 13 101 14 [1,4,11,9,0,3,7,13,12,0,6,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step380190 : Forces 13 101 14 [1,4,11,9,0,3,7,0,12,13,6,2] [] Required := by
  refine collision 0 4 8 10 25 ?_
  decide +kernel

theorem step307810 : Forces 13 101 13 [1,4,11,9,0,3,7,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step380187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380188⟩, True.intro⟩, True.intro⟩, step380189⟩, True.intro⟩, step380190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307811 : Forces 13 101 13 [1,4,11,9,0,3,7,0,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step215068 : Forces 13 101 12 [1,4,11,9,0,3,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step307807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307808⟩, True.intro⟩, True.intro⟩, step307809⟩, step307810⟩, step307811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307812 : Forces 13 101 13 [1,4,0,9,11,3,7,0,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step307813 : Forces 13 101 13 [1,4,12,9,11,3,7,0,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step380191 : Forces 13 101 14 [1,4,0,9,11,3,7,12,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step380192 : Forces 13 101 14 [1,4,13,9,11,3,7,12,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step439248 : Forces 13 101 16 [1,4,0,9,11,3,7,12,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439249 : Forces 13 101 16 [1,4,15,9,11,3,7,12,13,0,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step439250 : Forces 13 101 16 [1,4,0,9,11,3,7,12,13,15,6,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step420014 : Forces 13 101 15 [1,4,0,9,11,3,7,12,13,0,6,2] [] Required := by
  refine splitGap ?_ step439248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380193 : Forces 13 101 14 [1,4,0,9,11,3,7,12,13,0,6,2] [] Required := by
  refine advance 4 6 ?_ step420014
  decide +kernel

theorem step380194 : Forces 13 101 14 [1,4,0,9,11,3,7,12,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307814 : Forces 13 101 13 [1,4,0,9,11,3,7,12,0,0,6,2] [] Required := by
  refine splitGap ?_ step380191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380193⟩, step380194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380195 : Forces 13 101 14 [1,4,0,9,11,3,7,0,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380196 : Forces 13 101 14 [1,4,13,9,11,3,7,0,12,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c841c420c)] ?_
  decide +kernel

theorem step380197 : Forces 13 101 14 [1,4,0,9,11,3,7,13,12,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step380198 : Forces 13 101 14 [1,4,0,9,11,3,7,0,12,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307815 : Forces 13 101 13 [1,4,0,9,11,3,7,0,12,0,6,2] [] Required := by
  refine splitGap ?_ step380195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380197⟩, True.intro⟩, step380198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307816 : Forces 13 101 13 [1,4,0,9,11,3,7,0,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step215069 : Forces 13 101 12 [1,4,0,9,11,3,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step307812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307814⟩, step307815⟩, step307816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307817 : Forces 13 101 13 [1,4,0,9,0,3,7,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step307818 : Forces 13 101 13 [1,4,12,9,0,3,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step307819 : Forces 13 101 13 [1,4,0,9,12,3,7,11,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step380199 : Forces 13 101 14 [1,4,0,9,0,3,7,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380200 : Forces 13 101 14 [1,4,13,9,0,3,7,11,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step380201 : Forces 13 101 14 [1,4,0,9,13,3,7,11,12,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step380202 : Forces 13 101 14 [1,4,0,9,0,3,7,11,12,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step307820 : Forces 13 101 13 [1,4,0,9,0,3,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step380199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380200⟩, True.intro⟩, step380201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307821 : Forces 13 101 13 [1,4,0,9,0,3,7,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step215070 : Forces 13 101 12 [1,4,0,9,0,3,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step307817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307818⟩, True.intro⟩, step307819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307820⟩, step307821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307822 : Forces 13 101 13 [1,4,0,9,0,3,7,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step380203 : Forces 13 101 14 [1,4,12,9,0,3,7,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380204 : Forces 13 101 14 [1,4,12,9,13,3,7,0,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step420015 : Forces 13 101 15 [1,4,12,9,0,3,7,13,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step420016 : Forces 13 101 15 [1,4,12,9,14,3,7,13,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step420017 : Forces 13 101 15 [1,4,12,9,0,3,7,13,11,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step380205 : Forces 13 101 14 [1,4,12,9,0,3,7,13,11,0,6,2] [] Required := by
  refine splitGap ?_ step420015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380206 : Forces 13 101 14 [1,4,12,9,0,3,7,0,11,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step307823 : Forces 13 101 13 [1,4,12,9,0,3,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step380203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380204⟩, True.intro⟩, True.intro⟩, step380205⟩, True.intro⟩, step380206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380207 : Forces 13 101 14 [1,4,0,9,12,3,7,0,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380208 : Forces 13 101 14 [1,4,13,9,12,3,7,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step380209 : Forces 13 101 14 [1,4,0,9,12,3,7,13,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step380210 : Forces 13 101 14 [1,4,0,9,12,3,7,0,11,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step307824 : Forces 13 101 13 [1,4,0,9,12,3,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step380207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380209⟩, True.intro⟩, step380210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380211 : Forces 13 101 14 [1,4,0,9,0,3,7,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380212 : Forces 13 101 14 [1,4,13,9,0,3,7,12,11,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step380213 : Forces 13 101 14 [1,4,0,9,13,3,7,12,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step380214 : Forces 13 101 14 [1,4,0,9,0,3,7,12,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step307825 : Forces 13 101 13 [1,4,0,9,0,3,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step380211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380212⟩, True.intro⟩, step380213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380215 : Forces 13 101 14 [1,4,0,9,0,3,7,0,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380216 : Forces 13 101 14 [1,4,13,9,0,3,7,0,11,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step380217 : Forces 13 101 14 [1,4,0,9,13,3,7,0,11,12,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step380218 : Forces 13 101 14 [1,4,0,9,0,3,7,13,11,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step307826 : Forces 13 101 13 [1,4,0,9,0,3,7,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step380215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380216⟩, True.intro⟩, step380217⟩, True.intro⟩, True.intro⟩, step380218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215071 : Forces 13 101 12 [1,4,0,9,0,3,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step307822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307823⟩, True.intro⟩, step307824⟩, True.intro⟩, True.intro⟩, step307825⟩, True.intro⟩, step307826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307827 : Forces 13 101 13 [1,4,0,9,0,3,7,0,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step307828 : Forces 13 101 13 [1,4,12,9,0,3,7,0,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step380219 : Forces 13 101 14 [1,4,0,9,12,3,7,0,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step380220 : Forces 13 101 14 [1,4,13,9,12,3,7,0,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step420018 : Forces 13 101 15 [1,4,0,9,12,3,7,13,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420019 : Forces 13 101 15 [1,4,14,9,12,3,7,13,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420020 : Forces 13 101 15 [1,4,0,9,12,3,7,13,14,11,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step380221 : Forces 13 101 14 [1,4,0,9,12,3,7,13,0,11,6,2] [] Required := by
  refine splitGap ?_ step420018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380222 : Forces 13 101 14 [1,4,0,9,12,3,7,0,13,11,6,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step307829 : Forces 13 101 13 [1,4,0,9,12,3,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step380219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380221⟩, step380222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307830 : Forces 13 101 13 [1,4,0,9,0,3,7,12,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step380223 : Forces 13 101 14 [1,4,0,9,0,3,7,0,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380224 : Forces 13 101 14 [1,4,13,9,0,3,7,0,12,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380225 : Forces 13 101 14 [1,4,0,9,13,3,7,0,12,11,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step380226 : Forces 13 101 14 [1,4,0,9,0,3,7,13,12,11,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step307831 : Forces 13 101 13 [1,4,0,9,0,3,7,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step380223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380224⟩, True.intro⟩, step380225⟩, True.intro⟩, True.intro⟩, step380226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215072 : Forces 13 101 12 [1,4,0,9,0,3,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step307827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307828⟩, True.intro⟩, step307829⟩, True.intro⟩, True.intro⟩, step307830⟩, step307831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138125 : Forces 13 101 11 [1,4,0,9,0,3,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step215067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215068⟩, True.intro⟩, step215069⟩, True.intro⟩, True.intro⟩, step215070⟩, step215071⟩, step215072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77868 : Forces 13 101 10 [1,4,0,9,0,3,7,0,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step138125
  decide +kernel

theorem step77869 : Forces 13 101 10 [1,4,0,0,9,3,7,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x55321081218c6)] ?_
  decide +kernel

theorem step215073 : Forces 13 101 12 [1,4,0,0,0,3,7,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step215074 : Forces 13 101 12 [1,4,11,0,0,3,7,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step307832 : Forces 13 101 13 [1,4,0,11,0,3,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step307833 : Forces 13 101 13 [1,4,12,11,0,3,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step380227 : Forces 13 101 14 [1,4,0,11,12,3,7,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step380228 : Forces 13 101 14 [1,4,13,11,12,3,7,9,0,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xca64a50),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step380229 : Forces 13 101 14 [1,4,0,11,12,3,7,9,13,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step380230 : Forces 13 101 14 [1,4,0,11,12,3,7,9,0,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step307834 : Forces 13 101 13 [1,4,0,11,12,3,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step380227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380229⟩, step380230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380231 : Forces 13 101 14 [1,4,0,11,0,3,7,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380232 : Forces 13 101 14 [1,4,13,11,0,3,7,9,12,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step380233 : Forces 13 101 14 [1,4,0,11,13,3,7,9,12,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step380234 : Forces 13 101 14 [1,4,0,11,0,3,7,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step307835 : Forces 13 101 13 [1,4,0,11,0,3,7,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step380231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380232⟩, True.intro⟩, step380233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380235 : Forces 13 101 14 [1,4,0,11,0,3,7,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380236 : Forces 13 101 14 [1,4,13,11,0,3,7,9,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step380237 : Forces 13 101 14 [1,4,0,11,13,3,7,9,0,12,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step420021 : Forces 13 101 15 [1,4,0,11,0,3,7,9,13,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420022 : Forces 13 101 15 [1,4,14,11,0,3,7,9,13,12,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step420023 : Forces 13 101 15 [1,4,0,11,14,3,7,9,13,12,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step380238 : Forces 13 101 14 [1,4,0,11,0,3,7,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step420021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420022⟩, True.intro⟩, step420023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307836 : Forces 13 101 13 [1,4,0,11,0,3,7,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step380235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380236⟩, True.intro⟩, step380237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215075 : Forces 13 101 12 [1,4,0,11,0,3,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step307832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307833⟩, True.intro⟩, step307834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307835⟩, step307836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307837 : Forces 13 101 13 [1,4,0,0,11,3,7,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step307838 : Forces 13 101 13 [1,4,12,0,11,3,7,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step380239 : Forces 13 101 14 [1,4,0,12,11,3,7,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step380240 : Forces 13 101 14 [1,4,13,12,11,3,7,9,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step439251 : Forces 13 101 16 [1,4,0,12,11,3,7,9,13,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439252 : Forces 13 101 16 [1,4,15,12,11,3,7,9,13,0,6,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step439253 : Forces 13 101 16 [1,4,0,12,11,3,7,9,13,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step420024 : Forces 13 101 15 [1,4,0,12,11,3,7,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step439251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380241 : Forces 13 101 14 [1,4,0,12,11,3,7,9,13,0,6,2] [] Required := by
  refine advance 4 6 ?_ step420024
  decide +kernel

theorem step380242 : Forces 13 101 14 [1,4,0,12,11,3,7,9,0,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307839 : Forces 13 101 13 [1,4,0,12,11,3,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step380239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380241⟩, step380242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307840 : Forces 13 101 13 [1,4,0,0,11,3,7,9,12,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step307841 : Forces 13 101 13 [1,4,0,0,11,3,7,9,0,12,6,2] [] Required := by
  refine priced 3 [(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step215076 : Forces 13 101 12 [1,4,0,0,11,3,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step307837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307838⟩, step307839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307840⟩, step307841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307842 : Forces 13 101 13 [1,4,0,0,0,3,7,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step307843 : Forces 13 101 13 [1,4,12,0,0,3,7,9,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step380243 : Forces 13 101 14 [1,4,0,12,0,3,7,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380244 : Forces 13 101 14 [1,4,13,12,0,3,7,9,11,0,6,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step380245 : Forces 13 101 14 [1,4,0,12,13,3,7,9,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step380246 : Forces 13 101 14 [1,4,0,12,0,3,7,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step307844 : Forces 13 101 13 [1,4,0,12,0,3,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step380243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380244⟩, True.intro⟩, step380245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380247 : Forces 13 101 14 [1,4,0,0,12,3,7,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step380248 : Forces 13 101 14 [1,4,13,0,12,3,7,9,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step420025 : Forces 13 101 15 [1,4,0,13,12,3,7,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420026 : Forces 13 101 15 [1,4,14,13,12,3,7,9,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step420027 : Forces 13 101 15 [1,4,0,13,12,3,7,9,11,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380249 : Forces 13 101 14 [1,4,0,13,12,3,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step420025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380250 : Forces 13 101 14 [1,4,0,0,12,3,7,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step307845 : Forces 13 101 13 [1,4,0,0,12,3,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step380247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380248⟩, step380249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307846 : Forces 13 101 13 [1,4,0,0,0,3,7,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step215077 : Forces 13 101 12 [1,4,0,0,0,3,7,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step307842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307843⟩, step307844⟩, step307845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215078 : Forces 13 101 12 [1,4,0,0,0,3,7,9,0,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step138126 : Forces 13 101 11 [1,4,0,0,0,3,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step215073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215074⟩, step215075⟩, step215076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215077⟩, step215078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77870 : Forces 13 101 10 [1,4,0,0,0,3,7,9,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step138126
  decide +kernel

theorem step215079 : Forces 13 101 12 [1,4,0,0,0,3,7,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step307847 : Forces 13 101 13 [1,4,11,0,0,3,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step380251 : Forces 13 101 14 [1,4,11,12,0,3,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380252 : Forces 13 101 14 [1,4,11,12,13,3,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step380253 : Forces 13 101 14 [1,4,11,12,0,3,7,13,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step380254 : Forces 13 101 14 [1,4,11,12,0,3,7,0,9,13,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step307848 : Forces 13 101 13 [1,4,11,12,0,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step380251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380252⟩, True.intro⟩, True.intro⟩, step380253⟩, True.intro⟩, step380254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307849 : Forces 13 101 13 [1,4,11,0,12,3,7,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step380255 : Forces 13 101 14 [1,4,11,0,0,3,7,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step380256 : Forces 13 101 14 [1,4,11,13,0,3,7,12,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step380257 : Forces 13 101 14 [1,4,11,0,13,3,7,12,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380258 : Forces 13 101 14 [1,4,11,0,0,3,7,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step307850 : Forces 13 101 13 [1,4,11,0,0,3,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step380255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380256⟩, step380257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380259 : Forces 13 101 14 [1,4,11,0,0,3,7,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step380260 : Forces 13 101 14 [1,4,11,13,0,3,7,0,9,12,6,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step380261 : Forces 13 101 14 [1,4,11,0,13,3,7,0,9,12,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step380262 : Forces 13 101 14 [1,4,11,0,0,3,7,13,9,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step307851 : Forces 13 101 13 [1,4,11,0,0,3,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step380259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380260⟩, step380261⟩, True.intro⟩, True.intro⟩, step380262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215080 : Forces 13 101 12 [1,4,11,0,0,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step307847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307848⟩, step307849⟩, True.intro⟩, True.intro⟩, step307850⟩, True.intro⟩, step307851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307852 : Forces 13 101 13 [1,4,0,11,0,3,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step380263 : Forces 13 101 14 [1,4,12,11,0,3,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step380264 : Forces 13 101 14 [1,4,12,11,13,3,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step380265 : Forces 13 101 14 [1,4,12,11,0,3,7,13,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step380266 : Forces 13 101 14 [1,4,12,11,0,3,7,0,9,13,6,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step307853 : Forces 13 101 13 [1,4,12,11,0,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step380263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380264⟩, True.intro⟩, True.intro⟩, step380265⟩, True.intro⟩, step380266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380267 : Forces 13 101 14 [1,4,0,11,12,3,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step420028 : Forces 13 101 15 [1,4,13,11,12,3,7,0,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420029 : Forces 13 101 15 [1,4,13,11,12,3,7,14,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step420030 : Forces 13 101 15 [1,4,13,11,12,3,7,0,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380268 : Forces 13 101 14 [1,4,13,11,12,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step420028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420029⟩, True.intro⟩, step420030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380269 : Forces 13 101 14 [1,4,0,11,12,3,7,13,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step380270 : Forces 13 101 14 [1,4,0,11,12,3,7,0,9,13,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step307854 : Forces 13 101 13 [1,4,0,11,12,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step380267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380269⟩, True.intro⟩, step380270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380271 : Forces 13 101 14 [1,4,0,11,0,3,7,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380272 : Forces 13 101 14 [1,4,13,11,0,3,7,12,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step420031 : Forces 13 101 15 [1,4,0,11,13,3,7,12,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420032 : Forces 13 101 15 [1,4,14,11,13,3,7,12,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step420033 : Forces 13 101 15 [1,4,0,11,13,3,7,12,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step380273 : Forces 13 101 14 [1,4,0,11,13,3,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step420031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380274 : Forces 13 101 14 [1,4,0,11,0,3,7,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step307855 : Forces 13 101 13 [1,4,0,11,0,3,7,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step380271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380272⟩, True.intro⟩, step380273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380275 : Forces 13 101 14 [1,4,0,11,0,3,7,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380276 : Forces 13 101 14 [1,4,13,11,0,3,7,0,9,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step380277 : Forces 13 101 14 [1,4,0,11,13,3,7,0,9,12,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step380278 : Forces 13 101 14 [1,4,0,11,0,3,7,13,9,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step307856 : Forces 13 101 13 [1,4,0,11,0,3,7,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step380275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380276⟩, True.intro⟩, step380277⟩, True.intro⟩, True.intro⟩, step380278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215081 : Forces 13 101 12 [1,4,0,11,0,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step307852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307853⟩, True.intro⟩, step307854⟩, True.intro⟩, True.intro⟩, step307855⟩, True.intro⟩, step307856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307857 : Forces 13 101 13 [1,4,0,0,11,3,7,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step307858 : Forces 13 101 13 [1,4,12,0,11,3,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step380279 : Forces 13 101 14 [1,4,0,12,11,3,7,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step439254 : Forces 13 101 16 [1,4,13,12,11,3,7,0,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439255 : Forces 13 101 16 [1,4,13,12,11,3,7,15,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step439256 : Forces 13 101 16 [1,4,13,12,11,3,7,0,9,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step420034 : Forces 13 101 15 [1,4,13,12,11,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step439254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439255⟩, True.intro⟩, step439256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380280 : Forces 13 101 14 [1,4,13,12,11,3,7,0,9,0,6,2] [] Required := by
  refine advance 4 6 ?_ step420034
  decide +kernel

theorem step380281 : Forces 13 101 14 [1,4,0,12,11,3,7,13,9,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step380282 : Forces 13 101 14 [1,4,0,12,11,3,7,0,9,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307859 : Forces 13 101 13 [1,4,0,12,11,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step380279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380281⟩, True.intro⟩, step380282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307860 : Forces 13 101 13 [1,4,0,0,11,3,7,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step307861 : Forces 13 101 13 [1,4,0,0,11,3,7,0,9,12,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step215082 : Forces 13 101 12 [1,4,0,0,11,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step307857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307858⟩, step307859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307860⟩, True.intro⟩, step307861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307862 : Forces 13 101 13 [1,4,0,0,0,3,7,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step380283 : Forces 13 101 14 [1,4,12,0,0,3,7,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step380284 : Forces 13 101 14 [1,4,12,13,0,3,7,11,9,0,6,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step380285 : Forces 13 101 14 [1,4,12,0,13,3,7,11,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step380286 : Forces 13 101 14 [1,4,12,0,0,3,7,11,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step307863 : Forces 13 101 13 [1,4,12,0,0,3,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step380283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380284⟩, step380285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380287 : Forces 13 101 14 [1,4,0,12,0,3,7,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380288 : Forces 13 101 14 [1,4,13,12,0,3,7,11,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step420035 : Forces 13 101 15 [1,4,0,12,13,3,7,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420036 : Forces 13 101 15 [1,4,14,12,13,3,7,11,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step420037 : Forces 13 101 15 [1,4,0,12,13,3,7,11,9,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step380289 : Forces 13 101 14 [1,4,0,12,13,3,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step420035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380290 : Forces 13 101 14 [1,4,0,12,0,3,7,11,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step307864 : Forces 13 101 13 [1,4,0,12,0,3,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step380287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380288⟩, True.intro⟩, step380289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380291 : Forces 13 101 14 [1,4,0,0,12,3,7,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step380292 : Forces 13 101 14 [1,4,13,0,12,3,7,11,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step420038 : Forces 13 101 15 [1,4,0,13,12,3,7,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step420039 : Forces 13 101 15 [1,4,14,13,12,3,7,11,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step420040 : Forces 13 101 15 [1,4,0,13,12,3,7,11,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step380293 : Forces 13 101 14 [1,4,0,13,12,3,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step420038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380294 : Forces 13 101 14 [1,4,0,0,12,3,7,11,9,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step307865 : Forces 13 101 13 [1,4,0,0,12,3,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step380291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380292⟩, step380293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307866 : Forces 13 101 13 [1,4,0,0,0,3,7,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step215083 : Forces 13 101 12 [1,4,0,0,0,3,7,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step307862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307863⟩, step307864⟩, step307865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307867 : Forces 13 101 13 [1,4,0,0,0,3,7,0,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step307868 : Forces 13 101 13 [1,4,12,0,0,3,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step380295 : Forces 13 101 14 [1,4,0,12,0,3,7,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380296 : Forces 13 101 14 [1,4,13,12,0,3,7,0,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380297 : Forces 13 101 14 [1,4,0,12,13,3,7,0,9,11,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step380298 : Forces 13 101 14 [1,4,0,12,0,3,7,13,9,11,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step307869 : Forces 13 101 13 [1,4,0,12,0,3,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step380295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380296⟩, True.intro⟩, step380297⟩, True.intro⟩, True.intro⟩, step380298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380299 : Forces 13 101 14 [1,4,0,0,12,3,7,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step380300 : Forces 13 101 14 [1,4,13,0,12,3,7,0,9,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380301 : Forces 13 101 14 [1,4,0,13,12,3,7,0,9,11,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step380302 : Forces 13 101 14 [1,4,0,0,12,3,7,13,9,11,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step307870 : Forces 13 101 13 [1,4,0,0,12,3,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step380299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380300⟩, step380301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307871 : Forces 13 101 13 [1,4,0,0,0,3,7,12,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step215084 : Forces 13 101 12 [1,4,0,0,0,3,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step307867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307868⟩, step307869⟩, step307870⟩, True.intro⟩, True.intro⟩, step307871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138127 : Forces 13 101 11 [1,4,0,0,0,3,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step215079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215080⟩, step215081⟩, step215082⟩, True.intro⟩, True.intro⟩, step215083⟩, True.intro⟩, step215084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77871 : Forces 13 101 10 [1,4,0,0,0,3,7,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step138127
  decide +kernel

theorem step215085 : Forces 13 101 12 [1,4,0,0,0,3,7,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step215086 : Forces 13 101 12 [1,4,11,0,0,3,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step307872 : Forces 13 101 13 [1,4,0,11,0,3,7,0,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step307873 : Forces 13 101 13 [1,4,12,11,0,3,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307874 : Forces 13 101 13 [1,4,0,11,12,3,7,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step380303 : Forces 13 101 14 [1,4,0,11,0,3,7,12,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380304 : Forces 13 101 14 [1,4,13,11,0,3,7,12,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step420041 : Forces 13 101 15 [1,4,0,11,13,3,7,12,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420042 : Forces 13 101 15 [1,4,14,11,13,3,7,12,0,9,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step420043 : Forces 13 101 15 [1,4,0,11,13,3,7,12,14,9,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step380305 : Forces 13 101 14 [1,4,0,11,13,3,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step420041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380306 : Forces 13 101 14 [1,4,0,11,0,3,7,12,13,9,6,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step307875 : Forces 13 101 13 [1,4,0,11,0,3,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step380303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380304⟩, True.intro⟩, step380305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380307 : Forces 13 101 14 [1,4,0,11,0,3,7,0,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380308 : Forces 13 101 14 [1,4,13,11,0,3,7,0,12,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step380309 : Forces 13 101 14 [1,4,0,11,13,3,7,0,12,9,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step420044 : Forces 13 101 15 [1,4,0,11,0,3,7,13,12,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420045 : Forces 13 101 15 [1,4,14,11,0,3,7,13,12,9,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step420046 : Forces 13 101 15 [1,4,0,11,14,3,7,13,12,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step380310 : Forces 13 101 14 [1,4,0,11,0,3,7,13,12,9,6,2] [] Required := by
  refine splitGap ?_ step420044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420045⟩, True.intro⟩, step420046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307876 : Forces 13 101 13 [1,4,0,11,0,3,7,0,12,9,6,2] [] Required := by
  refine splitGap ?_ step380307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380308⟩, True.intro⟩, step380309⟩, True.intro⟩, True.intro⟩, step380310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215087 : Forces 13 101 12 [1,4,0,11,0,3,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step307872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307873⟩, True.intro⟩, step307874⟩, True.intro⟩, True.intro⟩, step307875⟩, step307876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215088 : Forces 13 101 12 [1,4,0,0,11,3,7,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step307877 : Forces 13 101 13 [1,4,0,0,0,3,7,11,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step307878 : Forces 13 101 13 [1,4,12,0,0,3,7,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step380311 : Forces 13 101 14 [1,4,0,12,0,3,7,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380312 : Forces 13 101 14 [1,4,13,12,0,3,7,11,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step380313 : Forces 13 101 14 [1,4,0,12,13,3,7,11,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step420047 : Forces 13 101 15 [1,4,0,12,0,3,7,11,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420048 : Forces 13 101 15 [1,4,14,12,0,3,7,11,13,9,6,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step420049 : Forces 13 101 15 [1,4,0,12,14,3,7,11,13,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step380314 : Forces 13 101 14 [1,4,0,12,0,3,7,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step420047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420048⟩, True.intro⟩, step420049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307879 : Forces 13 101 13 [1,4,0,12,0,3,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step380311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380312⟩, True.intro⟩, step380313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307880 : Forces 13 101 13 [1,4,0,0,12,3,7,11,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step307881 : Forces 13 101 13 [1,4,0,0,0,3,7,11,12,9,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step215089 : Forces 13 101 12 [1,4,0,0,0,3,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step307877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307878⟩, step307879⟩, step307880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307882 : Forces 13 101 13 [1,4,0,0,0,3,7,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step307883 : Forces 13 101 13 [1,4,12,0,0,3,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step380315 : Forces 13 101 14 [1,4,0,12,0,3,7,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380316 : Forces 13 101 14 [1,4,13,12,0,3,7,0,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step380317 : Forces 13 101 14 [1,4,0,12,13,3,7,0,11,9,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step380318 : Forces 13 101 14 [1,4,0,12,0,3,7,13,11,9,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step307884 : Forces 13 101 13 [1,4,0,12,0,3,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step380315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380316⟩, True.intro⟩, step380317⟩, True.intro⟩, True.intro⟩, step380318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307885 : Forces 13 101 13 [1,4,0,0,12,3,7,0,11,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step380319 : Forces 13 101 14 [1,4,0,0,0,3,7,12,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step380320 : Forces 13 101 14 [1,4,13,0,0,3,7,12,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step420050 : Forces 13 101 15 [1,4,0,13,0,3,7,12,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step420051 : Forces 13 101 15 [1,4,14,13,0,3,7,12,11,9,6,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step420052 : Forces 13 101 15 [1,4,0,13,14,3,7,12,11,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step380321 : Forces 13 101 14 [1,4,0,13,0,3,7,12,11,9,6,2] [] Required := by
  refine splitGap ?_ step420050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420051⟩, True.intro⟩, step420052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380322 : Forces 13 101 14 [1,4,0,0,13,3,7,12,11,9,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step307886 : Forces 13 101 13 [1,4,0,0,0,3,7,12,11,9,6,2] [] Required := by
  refine splitGap ?_ step380319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380320⟩, step380321⟩, step380322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215090 : Forces 13 101 12 [1,4,0,0,0,3,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step307882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307883⟩, step307884⟩, step307885⟩, True.intro⟩, True.intro⟩, step307886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138128 : Forces 13 101 11 [1,4,0,0,0,3,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step215085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215086⟩, step215087⟩, step215088⟩, True.intro⟩, True.intro⟩, step215089⟩, step215090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77872 : Forces 13 101 10 [1,4,0,0,0,3,7,0,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step138128
  decide +kernel

theorem step36868 : Forces 13 101 9 [1,4,0,0,0,3,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step77866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77867⟩, step77868⟩, step77869⟩, True.intro⟩, True.intro⟩, step77870⟩, step77871⟩, step77872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16472 : Forces 13 101 8 [1,4,0,0,0,3,7,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step36868
  decide +kernel

theorem step77873 : Forces 13 101 10 [1,4,0,0,0,3,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step138129 : Forces 13 101 11 [1,4,9,0,0,3,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step215091 : Forces 13 101 12 [1,4,9,10,0,3,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step215092 : Forces 13 101 12 [1,4,9,10,11,3,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215093 : Forces 13 101 12 [1,4,9,10,0,3,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step307887 : Forces 13 101 13 [1,4,9,10,0,3,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307888 : Forces 13 101 13 [1,4,9,10,12,3,0,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step307889 : Forces 13 101 13 [1,4,9,10,0,3,12,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step307890 : Forces 13 101 13 [1,4,9,10,0,3,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step215094 : Forces 13 101 12 [1,4,9,10,0,3,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step307887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307888⟩, True.intro⟩, step307889⟩, True.intro⟩, True.intro⟩, step307890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215095 : Forces 13 101 12 [1,4,9,10,0,3,0,7,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step138130 : Forces 13 101 11 [1,4,9,10,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step215091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215092⟩, True.intro⟩, step215093⟩, True.intro⟩, step215094⟩, step215095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138131 : Forces 13 101 11 [1,4,9,0,10,3,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step138132 : Forces 13 101 11 [1,4,9,0,0,3,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step215096 : Forces 13 101 12 [1,4,9,0,0,3,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step307891 : Forces 13 101 13 [1,4,9,11,0,3,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307892 : Forces 13 101 13 [1,4,9,11,12,3,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839439c8),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step447072 : Forces 13 101 17 [1,4,9,11,0,3,12,7,10,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step447073 : Forces 13 101 17 [1,4,9,11,16,3,12,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step447074 : Forces 13 101 17 [1,4,9,11,0,3,12,7,10,16,6,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step439257 : Forces 13 101 16 [1,4,9,11,0,3,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step447072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420053 : Forces 13 101 15 [1,4,9,11,0,3,12,7,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step439257
  decide +kernel

theorem step380323 : Forces 13 101 14 [1,4,9,11,0,3,12,7,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step420053
  decide +kernel

theorem step307893 : Forces 13 101 13 [1,4,9,11,0,3,12,7,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step380323
  decide +kernel

theorem step307894 : Forces 13 101 13 [1,4,9,11,0,3,0,7,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step215097 : Forces 13 101 12 [1,4,9,11,0,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step307891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307892⟩, True.intro⟩, step307893⟩, True.intro⟩, True.intro⟩, step307894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215098 : Forces 13 101 12 [1,4,9,0,11,3,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215099 : Forces 13 101 12 [1,4,9,0,0,3,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step215100 : Forces 13 101 12 [1,4,9,0,0,3,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step138133 : Forces 13 101 11 [1,4,9,0,0,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step215096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215097⟩, step215098⟩, True.intro⟩, step215099⟩, True.intro⟩, True.intro⟩, step215100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215101 : Forces 13 101 12 [1,4,9,0,0,3,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step307895 : Forces 13 101 13 [1,4,9,11,0,3,0,7,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step307896 : Forces 13 101 13 [1,4,9,11,12,3,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x1325282239cc),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step307897 : Forces 13 101 13 [1,4,9,11,0,3,12,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step307898 : Forces 13 101 13 [1,4,9,11,0,3,0,7,12,10,6,2] [] Required := by
  refine priced 10000 [(196,p 0x2641cc3c62903146),(196,p 0x1320e61a3148),(1961,p 0x1120e61a3148)] ?_
  decide +kernel

theorem step215102 : Forces 13 101 12 [1,4,9,11,0,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step307895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307896⟩, True.intro⟩, step307897⟩, True.intro⟩, step307898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215103 : Forces 13 101 12 [1,4,9,0,11,3,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step215104 : Forces 13 101 12 [1,4,9,0,0,3,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step215105 : Forces 13 101 12 [1,4,9,0,0,3,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step138134 : Forces 13 101 11 [1,4,9,0,0,3,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step215101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215102⟩, step215103⟩, True.intro⟩, step215104⟩, True.intro⟩, step215105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77874 : Forces 13 101 10 [1,4,9,0,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step138129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138130⟩, step138131⟩, True.intro⟩, step138132⟩, True.intro⟩, step138133⟩, step138134⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

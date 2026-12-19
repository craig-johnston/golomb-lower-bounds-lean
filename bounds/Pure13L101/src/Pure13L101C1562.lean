import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87172 : Forces 13 101 10 [1,7,0,4,0,0,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step87173 : Forces 13 101 10 [1,7,9,4,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step148937 : Forces 13 101 11 [1,7,0,4,9,0,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step148938 : Forces 13 101 11 [1,7,10,4,9,0,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step227056 : Forces 13 101 12 [1,7,0,4,9,10,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step227057 : Forces 13 101 12 [1,7,11,4,9,10,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step320190 : Forces 13 101 13 [1,7,0,4,9,10,6,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320191 : Forces 13 101 13 [1,7,12,4,9,10,6,11,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step320192 : Forces 13 101 13 [1,7,0,4,9,10,6,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step320193 : Forces 13 101 13 [1,7,0,4,9,10,6,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227058 : Forces 13 101 12 [1,7,0,4,9,10,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step320190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320192⟩, step320193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320194 : Forces 13 101 13 [1,7,0,4,9,10,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320195 : Forces 13 101 13 [1,7,12,4,9,10,6,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step320196 : Forces 13 101 13 [1,7,0,4,9,10,6,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step320197 : Forces 13 101 13 [1,7,0,4,9,10,6,0,11,12,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step227059 : Forces 13 101 12 [1,7,0,4,9,10,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step320194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320196⟩, True.intro⟩, step320197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227060 : Forces 13 101 12 [1,7,0,4,9,10,6,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148939 : Forces 13 101 11 [1,7,0,4,9,10,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227058⟩, step227059⟩, step227060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227061 : Forces 13 101 12 [1,7,0,4,9,0,6,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step227062 : Forces 13 101 12 [1,7,11,4,9,0,6,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step320198 : Forces 13 101 13 [1,7,0,4,9,11,6,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320199 : Forces 13 101 13 [1,7,12,4,9,11,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step425109 : Forces 13 101 15 [1,7,0,4,9,11,6,10,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425110 : Forces 13 101 15 [1,7,14,4,9,11,6,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425111 : Forces 13 101 15 [1,7,0,4,9,11,6,10,12,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step388586 : Forces 13 101 14 [1,7,0,4,9,11,6,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step425109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320200 : Forces 13 101 13 [1,7,0,4,9,11,6,10,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388586
  decide +kernel

theorem step320201 : Forces 13 101 13 [1,7,0,4,9,11,6,10,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227063 : Forces 13 101 12 [1,7,0,4,9,11,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step320198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320200⟩, step320201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320202 : Forces 13 101 13 [1,7,0,4,9,0,6,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320203 : Forces 13 101 13 [1,7,12,4,9,0,6,10,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320204 : Forces 13 101 13 [1,7,0,4,9,12,6,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step425112 : Forces 13 101 15 [1,7,0,4,9,0,6,10,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425113 : Forces 13 101 15 [1,7,14,4,9,0,6,10,11,12,3,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step425114 : Forces 13 101 15 [1,7,0,4,9,14,6,10,11,12,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step388587 : Forces 13 101 14 [1,7,0,4,9,0,6,10,11,12,3,2] [] Required := by
  refine splitGap ?_ step425112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425113⟩, True.intro⟩, True.intro⟩, step425114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320205 : Forces 13 101 13 [1,7,0,4,9,0,6,10,11,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388587
  decide +kernel

theorem step227064 : Forces 13 101 12 [1,7,0,4,9,0,6,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step320202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320203⟩, True.intro⟩, True.intro⟩, step320204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227065 : Forces 13 101 12 [1,7,0,4,9,0,6,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148940 : Forces 13 101 11 [1,7,0,4,9,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227062⟩, True.intro⟩, True.intro⟩, step227063⟩, True.intro⟩, True.intro⟩, step227064⟩, step227065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227066 : Forces 13 101 12 [1,7,0,4,9,0,6,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227067 : Forces 13 101 12 [1,7,11,4,9,0,6,0,10,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step320206 : Forces 13 101 13 [1,7,0,4,9,11,6,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320207 : Forces 13 101 13 [1,7,12,4,9,11,6,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step425115 : Forces 13 101 15 [1,7,0,4,9,11,6,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425116 : Forces 13 101 15 [1,7,14,4,9,11,6,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425117 : Forces 13 101 15 [1,7,0,4,9,11,6,12,10,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step388588 : Forces 13 101 14 [1,7,0,4,9,11,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320208 : Forces 13 101 13 [1,7,0,4,9,11,6,12,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388588
  decide +kernel

theorem step320209 : Forces 13 101 13 [1,7,0,4,9,11,6,0,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227068 : Forces 13 101 12 [1,7,0,4,9,11,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step320206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320208⟩, True.intro⟩, step320209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320210 : Forces 13 101 13 [1,7,0,4,9,0,6,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320211 : Forces 13 101 13 [1,7,12,4,9,0,6,11,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step320212 : Forces 13 101 13 [1,7,0,4,9,12,6,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step320213 : Forces 13 101 13 [1,7,0,4,9,0,6,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227069 : Forces 13 101 12 [1,7,0,4,9,0,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step320210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320211⟩, True.intro⟩, True.intro⟩, step320212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320214 : Forces 13 101 13 [1,7,0,4,9,0,6,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step320215 : Forces 13 101 13 [1,7,12,4,9,0,6,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320216 : Forces 13 101 13 [1,7,0,4,9,12,6,0,10,11,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step441799 : Forces 13 101 16 [1,7,0,4,9,0,6,12,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441800 : Forces 13 101 16 [1,7,15,4,9,0,6,12,10,11,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step441801 : Forces 13 101 16 [1,7,0,4,9,15,6,12,10,11,3,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step425118 : Forces 13 101 15 [1,7,0,4,9,0,6,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step441799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441800⟩, True.intro⟩, True.intro⟩, step441801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388589 : Forces 13 101 14 [1,7,0,4,9,0,6,12,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425118
  decide +kernel

theorem step320217 : Forces 13 101 13 [1,7,0,4,9,0,6,12,10,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388589
  decide +kernel

theorem step227070 : Forces 13 101 12 [1,7,0,4,9,0,6,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step320214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320215⟩, True.intro⟩, True.intro⟩, step320216⟩, True.intro⟩, step320217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148941 : Forces 13 101 11 [1,7,0,4,9,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227067⟩, True.intro⟩, True.intro⟩, step227068⟩, True.intro⟩, step227069⟩, True.intro⟩, step227070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148942 : Forces 13 101 11 [1,7,0,4,9,0,6,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87174 : Forces 13 101 10 [1,7,0,4,9,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148938⟩, True.intro⟩, True.intro⟩, step148939⟩, True.intro⟩, step148940⟩, step148941⟩, step148942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148943 : Forces 13 101 11 [1,7,0,4,0,9,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step227071 : Forces 13 101 12 [1,7,10,4,0,9,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step227072 : Forces 13 101 12 [1,7,10,4,11,9,6,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step227073 : Forces 13 101 12 [1,7,10,4,0,9,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step320218 : Forces 13 101 13 [1,7,10,4,0,9,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320219 : Forces 13 101 13 [1,7,10,4,12,9,6,0,11,0,3,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step320220 : Forces 13 101 13 [1,7,10,4,0,9,6,12,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step320221 : Forces 13 101 13 [1,7,10,4,0,9,6,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step227074 : Forces 13 101 12 [1,7,10,4,0,9,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step320218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320219⟩, True.intro⟩, True.intro⟩, step320220⟩, True.intro⟩, step320221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227075 : Forces 13 101 12 [1,7,10,4,0,9,6,0,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148944 : Forces 13 101 11 [1,7,10,4,0,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227072⟩, True.intro⟩, True.intro⟩, step227073⟩, step227074⟩, step227075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227076 : Forces 13 101 12 [1,7,0,4,10,9,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step227077 : Forces 13 101 12 [1,7,11,4,10,9,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step320222 : Forces 13 101 13 [1,7,0,4,10,9,6,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320223 : Forces 13 101 13 [1,7,12,4,10,9,6,11,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step320224 : Forces 13 101 13 [1,7,0,4,10,9,6,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step320225 : Forces 13 101 13 [1,7,0,4,10,9,6,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227078 : Forces 13 101 12 [1,7,0,4,10,9,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step320222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320224⟩, step320225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320226 : Forces 13 101 13 [1,7,0,4,10,9,6,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320227 : Forces 13 101 13 [1,7,12,4,10,9,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step320228 : Forces 13 101 13 [1,7,0,4,10,9,6,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step320229 : Forces 13 101 13 [1,7,0,4,10,9,6,0,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step227079 : Forces 13 101 12 [1,7,0,4,10,9,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step320226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320228⟩, True.intro⟩, step320229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227080 : Forces 13 101 12 [1,7,0,4,10,9,6,0,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148945 : Forces 13 101 11 [1,7,0,4,10,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227078⟩, step227079⟩, step227080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227081 : Forces 13 101 12 [1,7,0,4,0,9,6,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227082 : Forces 13 101 12 [1,7,11,4,0,9,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step227083 : Forces 13 101 12 [1,7,0,4,11,9,6,10,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step320230 : Forces 13 101 13 [1,7,0,4,0,9,6,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320231 : Forces 13 101 13 [1,7,12,4,0,9,6,10,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320232 : Forces 13 101 13 [1,7,0,4,12,9,6,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step320233 : Forces 13 101 13 [1,7,0,4,0,9,6,10,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step227084 : Forces 13 101 12 [1,7,0,4,0,9,6,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step320230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320231⟩, True.intro⟩, step320232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227085 : Forces 13 101 12 [1,7,0,4,0,9,6,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148946 : Forces 13 101 11 [1,7,0,4,0,9,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227082⟩, True.intro⟩, step227083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227084⟩, step227085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227086 : Forces 13 101 12 [1,7,0,4,0,9,6,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step227087 : Forces 13 101 12 [1,7,11,4,0,9,6,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step227088 : Forces 13 101 12 [1,7,0,4,11,9,6,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step320234 : Forces 13 101 13 [1,7,0,4,0,9,6,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step388590 : Forces 13 101 14 [1,7,12,4,0,9,6,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step388591 : Forces 13 101 14 [1,7,12,4,13,9,6,11,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step388592 : Forces 13 101 14 [1,7,12,4,0,9,6,11,10,13,3,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step320235 : Forces 13 101 13 [1,7,12,4,0,9,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step388590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320236 : Forces 13 101 13 [1,7,0,4,12,9,6,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step320237 : Forces 13 101 13 [1,7,0,4,0,9,6,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227089 : Forces 13 101 12 [1,7,0,4,0,9,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step320234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320235⟩, True.intro⟩, step320236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320238 : Forces 13 101 13 [1,7,0,4,0,9,6,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320239 : Forces 13 101 13 [1,7,12,4,0,9,6,0,10,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320240 : Forces 13 101 13 [1,7,0,4,12,9,6,0,10,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388593 : Forces 13 101 14 [1,7,0,4,0,9,6,12,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388594 : Forces 13 101 14 [1,7,13,4,0,9,6,12,10,11,3,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step388595 : Forces 13 101 14 [1,7,0,4,13,9,6,12,10,11,3,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step320241 : Forces 13 101 13 [1,7,0,4,0,9,6,12,10,11,3,2] [] Required := by
  refine splitGap ?_ step388593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388594⟩, True.intro⟩, step388595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227090 : Forces 13 101 12 [1,7,0,4,0,9,6,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step320238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320239⟩, True.intro⟩, step320240⟩, True.intro⟩, True.intro⟩, step320241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148947 : Forces 13 101 11 [1,7,0,4,0,9,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227087⟩, True.intro⟩, step227088⟩, True.intro⟩, True.intro⟩, step227089⟩, True.intro⟩, step227090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148948 : Forces 13 101 11 [1,7,0,4,0,9,6,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87175 : Forces 13 101 10 [1,7,0,4,0,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148944⟩, True.intro⟩, step148945⟩, True.intro⟩, True.intro⟩, step148946⟩, step148947⟩, step148948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148949 : Forces 13 101 11 [1,7,0,4,0,0,6,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step148950 : Forces 13 101 11 [1,7,10,4,0,0,6,9,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x194c94a07962948)] ?_
  decide +kernel

theorem step227091 : Forces 13 101 12 [1,7,0,4,10,0,6,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step227092 : Forces 13 101 12 [1,7,11,4,10,0,6,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step320242 : Forces 13 101 13 [1,7,0,4,10,11,6,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320243 : Forces 13 101 13 [1,7,12,4,10,11,6,9,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step320244 : Forces 13 101 13 [1,7,0,4,10,11,6,9,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step320245 : Forces 13 101 13 [1,7,0,4,10,11,6,9,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227093 : Forces 13 101 12 [1,7,0,4,10,11,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step320242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320244⟩, step320245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320246 : Forces 13 101 13 [1,7,0,4,10,0,6,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320247 : Forces 13 101 13 [1,7,12,4,10,0,6,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step320248 : Forces 13 101 13 [1,7,0,4,10,12,6,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320249 : Forces 13 101 13 [1,7,0,4,10,0,6,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227094 : Forces 13 101 12 [1,7,0,4,10,0,6,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step320246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320247⟩, True.intro⟩, True.intro⟩, step320248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227095 : Forces 13 101 12 [1,7,0,4,10,0,6,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148951 : Forces 13 101 11 [1,7,0,4,10,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227092⟩, True.intro⟩, True.intro⟩, step227093⟩, True.intro⟩, True.intro⟩, step227094⟩, step227095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227096 : Forces 13 101 12 [1,7,0,4,0,10,6,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227097 : Forces 13 101 12 [1,7,11,4,0,10,6,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step227098 : Forces 13 101 12 [1,7,0,4,11,10,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step320250 : Forces 13 101 13 [1,7,0,4,0,10,6,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320251 : Forces 13 101 13 [1,7,12,4,0,10,6,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step320252 : Forces 13 101 13 [1,7,0,4,12,10,6,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320253 : Forces 13 101 13 [1,7,0,4,0,10,6,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227099 : Forces 13 101 12 [1,7,0,4,0,10,6,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step320250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320251⟩, True.intro⟩, step320252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227100 : Forces 13 101 12 [1,7,0,4,0,10,6,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148952 : Forces 13 101 11 [1,7,0,4,0,10,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227097⟩, True.intro⟩, step227098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227099⟩, step227100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227101 : Forces 13 101 12 [1,7,0,4,0,0,6,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227102 : Forces 13 101 12 [1,7,11,4,0,0,6,9,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step227103 : Forces 13 101 12 [1,7,0,4,11,0,6,9,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step320254 : Forces 13 101 13 [1,7,0,4,0,11,6,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320255 : Forces 13 101 13 [1,7,12,4,0,11,6,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step388596 : Forces 13 101 14 [1,7,0,4,12,11,6,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388597 : Forces 13 101 14 [1,7,13,4,12,11,6,9,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step388598 : Forces 13 101 14 [1,7,0,4,12,11,6,9,10,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step320256 : Forces 13 101 13 [1,7,0,4,12,11,6,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step388596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320257 : Forces 13 101 13 [1,7,0,4,0,11,6,9,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227104 : Forces 13 101 12 [1,7,0,4,0,11,6,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step320254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320255⟩, True.intro⟩, step320256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227105 : Forces 13 101 12 [1,7,0,4,0,0,6,9,10,11,3,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step148953 : Forces 13 101 11 [1,7,0,4,0,0,6,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step227101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227102⟩, True.intro⟩, step227103⟩, step227104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148954 : Forces 13 101 11 [1,7,0,4,0,0,6,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87176 : Forces 13 101 10 [1,7,0,4,0,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step148949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148950⟩, True.intro⟩, step148951⟩, step148952⟩, True.intro⟩, True.intro⟩, step148953⟩, step148954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148955 : Forces 13 101 11 [1,7,0,4,0,0,6,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227106 : Forces 13 101 12 [1,7,10,4,0,0,6,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step227107 : Forces 13 101 12 [1,7,10,4,11,0,6,0,9,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step227108 : Forces 13 101 12 [1,7,10,4,0,11,6,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step227109 : Forces 13 101 12 [1,7,10,4,0,0,6,11,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step227110 : Forces 13 101 12 [1,7,10,4,0,0,6,0,9,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148956 : Forces 13 101 11 [1,7,10,4,0,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227107⟩, step227108⟩, True.intro⟩, step227109⟩, True.intro⟩, step227110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227111 : Forces 13 101 12 [1,7,0,4,10,0,6,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227112 : Forces 13 101 12 [1,7,11,4,10,0,6,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step320258 : Forces 13 101 13 [1,7,0,4,10,11,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320259 : Forces 13 101 13 [1,7,12,4,10,11,6,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step320260 : Forces 13 101 13 [1,7,0,4,10,11,6,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step320261 : Forces 13 101 13 [1,7,0,4,10,11,6,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227113 : Forces 13 101 12 [1,7,0,4,10,11,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step320258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320260⟩, True.intro⟩, step320261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320262 : Forces 13 101 13 [1,7,0,4,10,0,6,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320263 : Forces 13 101 13 [1,7,12,4,10,0,6,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step320264 : Forces 13 101 13 [1,7,0,4,10,12,6,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320265 : Forces 13 101 13 [1,7,0,4,10,0,6,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227114 : Forces 13 101 12 [1,7,0,4,10,0,6,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step320262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320263⟩, True.intro⟩, True.intro⟩, step320264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227115 : Forces 13 101 12 [1,7,0,4,10,0,6,0,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step148957 : Forces 13 101 11 [1,7,0,4,10,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227112⟩, True.intro⟩, True.intro⟩, step227113⟩, True.intro⟩, step227114⟩, True.intro⟩, step227115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227116 : Forces 13 101 12 [1,7,0,4,0,10,6,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320266 : Forces 13 101 13 [1,7,11,4,0,10,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320267 : Forces 13 101 13 [1,7,11,4,12,10,6,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step320268 : Forces 13 101 13 [1,7,11,4,0,10,6,12,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step320269 : Forces 13 101 13 [1,7,11,4,0,10,6,0,9,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227117 : Forces 13 101 12 [1,7,11,4,0,10,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step320266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320267⟩, True.intro⟩, True.intro⟩, step320268⟩, True.intro⟩, step320269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320270 : Forces 13 101 13 [1,7,0,4,11,10,6,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320271 : Forces 13 101 13 [1,7,12,4,11,10,6,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step320272 : Forces 13 101 13 [1,7,0,4,11,10,6,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step320273 : Forces 13 101 13 [1,7,0,4,11,10,6,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227118 : Forces 13 101 12 [1,7,0,4,11,10,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step320270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320272⟩, True.intro⟩, step320273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320274 : Forces 13 101 13 [1,7,0,4,0,10,6,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320275 : Forces 13 101 13 [1,7,12,4,0,10,6,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step320276 : Forces 13 101 13 [1,7,0,4,12,10,6,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320277 : Forces 13 101 13 [1,7,0,4,0,10,6,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227119 : Forces 13 101 12 [1,7,0,4,0,10,6,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step320274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320275⟩, True.intro⟩, step320276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227120 : Forces 13 101 12 [1,7,0,4,0,10,6,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148958 : Forces 13 101 11 [1,7,0,4,0,10,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227117⟩, True.intro⟩, step227118⟩, True.intro⟩, True.intro⟩, step227119⟩, True.intro⟩, step227120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227121 : Forces 13 101 12 [1,7,0,4,0,0,6,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227122 : Forces 13 101 12 [1,7,11,4,0,0,6,10,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step320278 : Forces 13 101 13 [1,7,0,4,11,0,6,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320279 : Forces 13 101 13 [1,7,12,4,11,0,6,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step388599 : Forces 13 101 14 [1,7,0,4,11,12,6,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388600 : Forces 13 101 14 [1,7,13,4,11,12,6,10,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step388601 : Forces 13 101 14 [1,7,0,4,11,12,6,10,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step320280 : Forces 13 101 13 [1,7,0,4,11,12,6,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step388599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320281 : Forces 13 101 13 [1,7,0,4,11,0,6,10,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227123 : Forces 13 101 12 [1,7,0,4,11,0,6,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step320278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320279⟩, True.intro⟩, True.intro⟩, step320280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320282 : Forces 13 101 13 [1,7,0,4,0,11,6,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320283 : Forces 13 101 13 [1,7,12,4,0,11,6,10,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step320284 : Forces 13 101 13 [1,7,0,4,12,11,6,10,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step320285 : Forces 13 101 13 [1,7,0,4,0,11,6,10,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227124 : Forces 13 101 12 [1,7,0,4,0,11,6,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step320282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320283⟩, True.intro⟩, step320284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227125 : Forces 13 101 12 [1,7,0,4,0,0,6,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148959 : Forces 13 101 11 [1,7,0,4,0,0,6,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step227121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227122⟩, True.intro⟩, step227123⟩, step227124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227126 : Forces 13 101 12 [1,7,0,4,0,0,6,0,9,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227127 : Forces 13 101 12 [1,7,11,4,0,0,6,0,9,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step227128 : Forces 13 101 12 [1,7,0,4,11,0,6,0,9,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step320286 : Forces 13 101 13 [1,7,0,4,0,11,6,0,9,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step320287 : Forces 13 101 13 [1,7,12,4,0,11,6,0,9,10,3,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step425119 : Forces 13 101 15 [1,7,0,4,12,11,6,0,9,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step425120 : Forces 13 101 15 [1,7,14,4,12,11,6,0,9,10,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step425121 : Forces 13 101 15 [1,7,0,4,12,11,6,14,9,10,3,2] [] Required := by
  refine collision 3 7 7 10 33 ?_
  decide +kernel

theorem step388602 : Forces 13 101 14 [1,7,0,4,12,11,6,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step425119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320288 : Forces 13 101 13 [1,7,0,4,12,11,6,0,9,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388602
  decide +kernel

theorem step320289 : Forces 13 101 13 [1,7,0,4,0,11,6,12,9,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step227129 : Forces 13 101 12 [1,7,0,4,0,11,6,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step320286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320287⟩, True.intro⟩, step320288⟩, True.intro⟩, True.intro⟩, step320289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227130 : Forces 13 101 12 [1,7,0,4,0,0,6,11,9,10,3,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step148960 : Forces 13 101 11 [1,7,0,4,0,0,6,0,9,10,3,2] [] Required := by
  refine splitGap ?_ step227126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227127⟩, True.intro⟩, step227128⟩, step227129⟩, True.intro⟩, step227130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87177 : Forces 13 101 10 [1,7,0,4,0,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step148955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148956⟩, True.intro⟩, step148957⟩, step148958⟩, True.intro⟩, step148959⟩, True.intro⟩, step148960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148961 : Forces 13 101 11 [1,7,0,4,0,0,6,0,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step148962 : Forces 13 101 11 [1,7,10,4,0,0,6,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step148963 : Forces 13 101 11 [1,7,0,4,10,0,6,0,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step227131 : Forces 13 101 12 [1,7,0,4,0,10,6,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step227132 : Forces 13 101 12 [1,7,11,4,0,10,6,0,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x5512107162948),(1,p 0x1544841c294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step227133 : Forces 13 101 12 [1,7,0,4,11,10,6,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step388603 : Forces 13 101 14 [1,7,0,4,0,10,6,11,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388604 : Forces 13 101 14 [1,7,13,4,0,10,6,11,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step388605 : Forces 13 101 14 [1,7,0,4,13,10,6,11,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step388606 : Forces 13 101 14 [1,7,0,4,0,10,6,11,13,9,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step320290 : Forces 13 101 13 [1,7,0,4,0,10,6,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step388603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388604⟩, True.intro⟩, step388605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227134 : Forces 13 101 12 [1,7,0,4,0,10,6,11,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320290
  decide +kernel

theorem step388607 : Forces 13 101 14 [1,7,0,4,0,10,6,0,11,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step388608 : Forces 13 101 14 [1,7,13,4,0,10,6,0,11,9,3,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step388609 : Forces 13 101 14 [1,7,0,4,13,10,6,0,11,9,3,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step441802 : Forces 13 101 16 [1,7,0,4,0,10,6,13,11,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441803 : Forces 13 101 16 [1,7,15,4,0,10,6,13,11,9,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step441804 : Forces 13 101 16 [1,7,0,4,15,10,6,13,11,9,3,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step425122 : Forces 13 101 15 [1,7,0,4,0,10,6,13,11,9,3,2] [] Required := by
  refine splitGap ?_ step441802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441803⟩, True.intro⟩, step441804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388610 : Forces 13 101 14 [1,7,0,4,0,10,6,13,11,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425122
  decide +kernel

theorem step320291 : Forces 13 101 13 [1,7,0,4,0,10,6,0,11,9,3,2] [] Required := by
  refine splitGap ?_ step388607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388608⟩, True.intro⟩, step388609⟩, True.intro⟩, True.intro⟩, step388610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227135 : Forces 13 101 12 [1,7,0,4,0,10,6,0,11,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320291
  decide +kernel

theorem step148964 : Forces 13 101 11 [1,7,0,4,0,10,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step227131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227132⟩, True.intro⟩, step227133⟩, True.intro⟩, True.intro⟩, step227134⟩, step227135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227136 : Forces 13 101 12 [1,7,0,4,0,0,6,10,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step227137 : Forces 13 101 12 [1,7,11,4,0,0,6,10,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0xa4a47962948),(1,p 0x29291e294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step227138 : Forces 13 101 12 [1,7,0,4,11,0,6,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step388611 : Forces 13 101 14 [1,7,0,4,0,11,6,10,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388612 : Forces 13 101 14 [1,7,13,4,0,11,6,10,0,9,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step388613 : Forces 13 101 14 [1,7,0,4,13,11,6,10,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step388614 : Forces 13 101 14 [1,7,0,4,0,11,6,10,13,9,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step320292 : Forces 13 101 13 [1,7,0,4,0,11,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step388611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388612⟩, True.intro⟩, step388613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227139 : Forces 13 101 12 [1,7,0,4,0,11,6,10,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320292
  decide +kernel

theorem step227140 : Forces 13 101 12 [1,7,0,4,0,0,6,10,11,9,3,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step148965 : Forces 13 101 11 [1,7,0,4,0,0,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step227136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227137⟩, True.intro⟩, step227138⟩, step227139⟩, True.intro⟩, True.intro⟩, step227140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227141 : Forces 13 101 12 [1,7,0,4,0,0,6,0,10,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227142 : Forces 13 101 12 [1,7,11,4,0,0,6,0,10,9,3,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step388615 : Forces 13 101 14 [1,7,0,4,11,0,6,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388616 : Forces 13 101 14 [1,7,13,4,11,0,6,0,10,9,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step388617 : Forces 13 101 14 [1,7,0,4,11,13,6,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step388618 : Forces 13 101 14 [1,7,0,4,11,0,6,13,10,9,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step320293 : Forces 13 101 13 [1,7,0,4,11,0,6,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step388615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388616⟩, True.intro⟩, True.intro⟩, step388617⟩, True.intro⟩, step388618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227143 : Forces 13 101 12 [1,7,0,4,11,0,6,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320293
  decide +kernel

theorem step388619 : Forces 13 101 14 [1,7,0,4,0,11,6,0,10,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step388620 : Forces 13 101 14 [1,7,13,4,0,11,6,0,10,9,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step388621 : Forces 13 101 14 [1,7,0,4,13,11,6,0,10,9,3,2] [] Required := by
  refine collision 4 6 8 12 24 ?_
  decide +kernel

theorem step388622 : Forces 13 101 14 [1,7,0,4,0,11,6,13,10,9,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step320294 : Forces 13 101 13 [1,7,0,4,0,11,6,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step388619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388620⟩, True.intro⟩, step388621⟩, True.intro⟩, True.intro⟩, step388622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227144 : Forces 13 101 12 [1,7,0,4,0,11,6,0,10,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320294
  decide +kernel

theorem step227145 : Forces 13 101 12 [1,7,0,4,0,0,6,11,10,9,3,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step148966 : Forces 13 101 11 [1,7,0,4,0,0,6,0,10,9,3,2] [] Required := by
  refine splitGap ?_ step227141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227142⟩, True.intro⟩, step227143⟩, step227144⟩, True.intro⟩, step227145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87178 : Forces 13 101 10 [1,7,0,4,0,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step148961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148962⟩, True.intro⟩, step148963⟩, step148964⟩, True.intro⟩, step148965⟩, step148966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42159 : Forces 13 101 9 [1,7,0,4,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87173⟩, True.intro⟩, step87174⟩, step87175⟩, True.intro⟩, step87176⟩, step87177⟩, step87178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19099 : Forces 13 101 8 [1,7,0,4,0,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42159
  decide +kernel

end Pure13L101

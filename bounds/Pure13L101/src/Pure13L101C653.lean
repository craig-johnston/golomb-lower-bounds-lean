import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30553 : Forces 13 101 9 [1,0,7,4,0,0,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step30554 : Forces 13 101 9 [1,8,7,4,0,0,6,0,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step30555 : Forces 13 101 9 [1,0,7,4,8,0,6,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step30556 : Forces 13 101 9 [1,0,7,4,0,8,6,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e21061e314814a3122082)] ?_
  decide +kernel

theorem step64727 : Forces 13 101 10 [1,0,7,4,0,0,6,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step64728 : Forces 13 101 10 [1,9,7,4,0,0,6,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step64729 : Forces 13 101 10 [1,0,7,4,9,0,6,8,0,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step119241 : Forces 13 101 11 [1,0,7,4,0,9,6,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119242 : Forces 13 101 11 [1,10,7,4,0,9,6,8,0,0,2,3] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step119243 : Forces 13 101 11 [1,0,7,4,10,9,6,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step119244 : Forces 13 101 11 [1,0,7,4,0,9,6,8,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step119245 : Forces 13 101 11 [1,0,7,4,0,9,6,8,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64730 : Forces 13 101 10 [1,0,7,4,0,9,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119242⟩, True.intro⟩, True.intro⟩, step119243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119244⟩, step119245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64731 : Forces 13 101 10 [1,0,7,4,0,0,6,8,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c9a239481ca3162882),(3,p 0x64b52489a294814a3122082),(1,p 0xc52889a294814a3122082),(2,p 0x318c)] ?_
  decide +kernel

theorem step64732 : Forces 13 101 10 [1,0,7,4,0,0,6,8,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30557 : Forces 13 101 9 [1,0,7,4,0,0,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64728⟩, True.intro⟩, True.intro⟩, step64729⟩, step64730⟩, True.intro⟩, True.intro⟩, step64731⟩, step64732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30558 : Forces 13 101 9 [1,0,7,4,0,0,6,0,8,0,2,3] [] Required := by
  refine priced 10002 [(98,p 0x32629264b41c9a239481ca3162882),(98,p 0x32629264a41c9a239481ca3162882),(98,p 0x32629264a41c9a2394818a3162882),(294,p 0x3262924c941c99e314818a3122082),(294,p 0x3262924c941c89e314814a3122082),(687,p 0x325a924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step30559 : Forces 13 101 9 [1,0,7,4,0,0,6,0,0,8,2,3] [] Required := by
  refine priced 10002 [(323,p 0x1964c41c9a239481ca3162882),(322,p 0x195c941c89e314814a3122082),(484,p 0x194c841c89e314814a3122082),(484,p 0x9a2420e3cb14a40e1882),(322,p 0x26890838f14a50a1082)] ?_
  decide +kernel

theorem step14016 : Forces 13 101 8 [1,0,7,4,0,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30554⟩, True.intro⟩, True.intro⟩, step30555⟩, step30556⟩, True.intro⟩, step30557⟩, step30558⟩, step30559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30560 : Forces 13 101 9 [1,0,0,4,7,0,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step119246 : Forces 13 101 11 [1,8,0,4,7,0,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step119247 : Forces 13 101 11 [1,8,10,4,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step277282 : Forces 13 101 13 [1,8,0,4,7,10,6,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step277283 : Forces 13 101 13 [1,8,12,4,7,10,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step362121 : Forces 13 101 14 [1,8,0,4,7,10,6,12,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362122 : Forces 13 101 14 [1,8,13,4,7,10,6,12,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step410634 : Forces 13 101 15 [1,8,0,4,7,10,6,12,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410635 : Forces 13 101 15 [1,8,14,4,7,10,6,12,13,0,2,3] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step410636 : Forces 13 101 15 [1,8,0,4,7,10,6,12,13,14,2,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step362123 : Forces 13 101 14 [1,8,0,4,7,10,6,12,13,0,2,3] [] Required := by
  refine splitGap ?_ step410634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362124 : Forces 13 101 14 [1,8,0,4,7,10,6,12,0,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step277284 : Forces 13 101 13 [1,8,0,4,7,10,6,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step362121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362123⟩, step362124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362125 : Forces 13 101 14 [1,8,0,4,7,10,6,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362126 : Forces 13 101 14 [1,8,13,4,7,10,6,0,12,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step410637 : Forces 13 101 15 [1,8,0,4,7,10,6,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410638 : Forces 13 101 15 [1,8,14,4,7,10,6,13,12,0,2,3] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step410639 : Forces 13 101 15 [1,8,0,4,7,10,6,13,12,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362127 : Forces 13 101 14 [1,8,0,4,7,10,6,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step410637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362128 : Forces 13 101 14 [1,8,0,4,7,10,6,0,12,13,2,3] [] Required := by
  refine collision 3 7 8 11 27 ?_
  decide +kernel

theorem step277285 : Forces 13 101 13 [1,8,0,4,7,10,6,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step362125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362127⟩, True.intro⟩, step362128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277286 : Forces 13 101 13 [1,8,0,4,7,10,6,0,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189615 : Forces 13 101 12 [1,8,0,4,7,10,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step277282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277284⟩, step277285⟩, step277286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119248 : Forces 13 101 11 [1,8,0,4,7,10,6,0,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step189615
  decide +kernel

theorem step277287 : Forces 13 101 13 [1,8,0,4,7,0,6,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step277288 : Forces 13 101 13 [1,8,12,4,7,0,6,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step362129 : Forces 13 101 14 [1,8,0,4,7,12,6,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362130 : Forces 13 101 14 [1,8,13,4,7,12,6,10,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step362131 : Forces 13 101 14 [1,8,0,4,7,12,6,10,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362132 : Forces 13 101 14 [1,8,0,4,7,12,6,10,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277289 : Forces 13 101 13 [1,8,0,4,7,12,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step362129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362131⟩, step362132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362133 : Forces 13 101 14 [1,8,0,4,7,0,6,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362134 : Forces 13 101 14 [1,8,13,4,7,0,6,10,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step362135 : Forces 13 101 14 [1,8,0,4,7,13,6,10,12,0,2,3] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step362136 : Forces 13 101 14 [1,8,0,4,7,0,6,10,12,13,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step277290 : Forces 13 101 13 [1,8,0,4,7,0,6,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step362133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362134⟩, True.intro⟩, True.intro⟩, step362135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362137 : Forces 13 101 14 [1,8,0,4,7,0,6,10,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step362138 : Forces 13 101 14 [1,8,13,4,7,0,6,10,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step435153 : Forces 13 101 16 [1,8,0,4,7,13,6,10,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435154 : Forces 13 101 16 [1,8,15,4,7,13,6,10,0,12,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step435155 : Forces 13 101 16 [1,8,0,4,7,13,6,10,15,12,2,3] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step410640 : Forces 13 101 15 [1,8,0,4,7,13,6,10,0,12,2,3] [] Required := by
  refine splitGap ?_ step435153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362139 : Forces 13 101 14 [1,8,0,4,7,13,6,10,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410640
  decide +kernel

theorem step362140 : Forces 13 101 14 [1,8,0,4,7,0,6,10,13,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step277291 : Forces 13 101 13 [1,8,0,4,7,0,6,10,0,12,2,3] [] Required := by
  refine splitGap ?_ step362137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362138⟩, True.intro⟩, True.intro⟩, step362139⟩, True.intro⟩, True.intro⟩, step362140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189616 : Forces 13 101 12 [1,8,0,4,7,0,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step277287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277288⟩, True.intro⟩, True.intro⟩, step277289⟩, True.intro⟩, True.intro⟩, step277290⟩, step277291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119249 : Forces 13 101 11 [1,8,0,4,7,0,6,10,0,0,2,3] [] Required := by
  refine advance 3 5 ?_ step189616
  decide +kernel

theorem step277292 : Forces 13 101 13 [1,8,0,4,7,0,6,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step277293 : Forces 13 101 13 [1,8,12,4,7,0,6,0,10,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step362141 : Forces 13 101 14 [1,8,0,4,7,12,6,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362142 : Forces 13 101 14 [1,8,13,4,7,12,6,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step362143 : Forces 13 101 14 [1,8,0,4,7,12,6,13,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362144 : Forces 13 101 14 [1,8,0,4,7,12,6,0,10,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277294 : Forces 13 101 13 [1,8,0,4,7,12,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step362141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362143⟩, True.intro⟩, step362144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362145 : Forces 13 101 14 [1,8,0,4,7,0,6,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362146 : Forces 13 101 14 [1,8,13,4,7,0,6,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step410641 : Forces 13 101 15 [1,8,0,4,7,13,6,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410642 : Forces 13 101 15 [1,8,14,4,7,13,6,12,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step410643 : Forces 13 101 15 [1,8,0,4,7,13,6,12,10,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362147 : Forces 13 101 14 [1,8,0,4,7,13,6,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step410641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362148 : Forces 13 101 14 [1,8,0,4,7,0,6,12,10,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step277295 : Forces 13 101 13 [1,8,0,4,7,0,6,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step362145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362146⟩, True.intro⟩, True.intro⟩, step362147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362149 : Forces 13 101 14 [1,8,0,4,7,0,6,0,10,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step362150 : Forces 13 101 14 [1,8,13,4,7,0,6,0,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step362151 : Forces 13 101 14 [1,8,0,4,7,13,6,0,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step435156 : Forces 13 101 16 [1,8,0,4,7,0,6,13,10,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435157 : Forces 13 101 16 [1,8,15,4,7,0,6,13,10,12,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step435158 : Forces 13 101 16 [1,8,0,4,7,15,6,13,10,12,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step410644 : Forces 13 101 15 [1,8,0,4,7,0,6,13,10,12,2,3] [] Required := by
  refine splitGap ?_ step435156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435157⟩, True.intro⟩, True.intro⟩, step435158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362152 : Forces 13 101 14 [1,8,0,4,7,0,6,13,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410644
  decide +kernel

theorem step277296 : Forces 13 101 13 [1,8,0,4,7,0,6,0,10,12,2,3] [] Required := by
  refine splitGap ?_ step362149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362150⟩, True.intro⟩, True.intro⟩, step362151⟩, True.intro⟩, step362152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189617 : Forces 13 101 12 [1,8,0,4,7,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step277292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277293⟩, True.intro⟩, True.intro⟩, step277294⟩, True.intro⟩, step277295⟩, True.intro⟩, step277296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119250 : Forces 13 101 11 [1,8,0,4,7,0,6,0,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step189617
  decide +kernel

theorem step119251 : Forces 13 101 11 [1,8,0,4,7,0,6,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step64733 : Forces 13 101 10 [1,8,0,4,7,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119247⟩, True.intro⟩, True.intro⟩, step119248⟩, True.intro⟩, step119249⟩, step119250⟩, step119251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30561 : Forces 13 101 9 [1,8,0,4,7,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64733
  decide +kernel

theorem step30562 : Forces 13 101 9 [1,0,8,4,7,0,6,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step30563 : Forces 13 101 9 [1,0,0,4,7,8,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step30564 : Forces 13 101 9 [1,0,0,4,7,0,6,8,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step64734 : Forces 13 101 10 [1,0,0,4,7,0,6,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step277297 : Forces 13 101 13 [1,9,0,4,7,0,6,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step277298 : Forces 13 101 13 [1,9,12,4,7,0,6,0,8,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277299 : Forces 13 101 13 [1,9,0,4,7,12,6,0,8,0,2,3] [] Required := by
  refine priced 41 [(2,p 0xc98a4992d07128308414420834518828c2),(3,p 0x3262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step277300 : Forces 13 101 13 [1,9,0,4,7,0,6,12,8,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c5205a8e4c8314418834518828c2),(86,p 0x64c5245a9044731439882c518828c2),(86,p 0x32629244731439882c518828c2)] ?_
  decide +kernel

theorem step362153 : Forces 13 101 14 [1,9,0,4,7,0,6,0,8,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step362154 : Forces 13 101 14 [1,9,13,4,7,0,6,0,8,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step362155 : Forces 13 101 14 [1,9,0,4,7,13,6,0,8,12,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step362156 : Forces 13 101 14 [1,9,0,4,7,0,6,13,8,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step277301 : Forces 13 101 13 [1,9,0,4,7,0,6,0,8,12,2,3] [] Required := by
  refine splitGap ?_ step362153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362154⟩, True.intro⟩, True.intro⟩, step362155⟩, True.intro⟩, step362156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189618 : Forces 13 101 12 [1,9,0,4,7,0,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step277297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277298⟩, True.intro⟩, True.intro⟩, step277299⟩, True.intro⟩, step277300⟩, True.intro⟩, step277301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119252 : Forces 13 101 11 [1,9,0,4,7,0,6,0,8,0,2,3] [] Required := by
  refine advance 3 5 ?_ step189618
  decide +kernel

theorem step64735 : Forces 13 101 10 [1,9,0,4,7,0,6,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119252
  decide +kernel

theorem step64736 : Forces 13 101 10 [1,0,9,4,7,0,6,0,8,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step64737 : Forces 13 101 10 [1,0,0,4,7,9,6,0,8,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step64738 : Forces 13 101 10 [1,0,0,4,7,0,6,9,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step64739 : Forces 13 101 10 [1,0,0,4,7,0,6,0,8,9,2,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step30565 : Forces 13 101 9 [1,0,0,4,7,0,6,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64735⟩, step64736⟩, True.intro⟩, True.intro⟩, step64737⟩, True.intro⟩, step64738⟩, True.intro⟩, step64739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30566 : Forces 13 101 9 [1,0,0,4,7,0,6,0,0,8,2,3] [] Required := by
  refine priced 20 [(1,p 0x1964c41c89062883106962882),(1,p 0x194c841c88e62873105922082),(3,p 0x990840631838a1082)] ?_
  decide +kernel

theorem step14017 : Forces 13 101 8 [1,0,0,4,7,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30561⟩, step30562⟩, True.intro⟩, True.intro⟩, step30563⟩, True.intro⟩, step30564⟩, step30565⟩, step30566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30567 : Forces 13 101 9 [1,0,0,4,0,7,6,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step119253 : Forces 13 101 11 [1,8,0,4,0,7,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step119254 : Forces 13 101 11 [1,8,10,4,0,7,6,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0x6594c941c420c3c62902946),(667,p 0x329a6420e21061a2948),(667,p 0x264210)] ?_
  decide +kernel

theorem step189619 : Forces 13 101 12 [1,8,0,4,10,7,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step189620 : Forces 13 101 12 [1,8,11,4,10,7,6,0,0,0,2,3] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step189621 : Forces 13 101 12 [1,8,0,4,10,7,6,11,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step277302 : Forces 13 101 13 [1,8,0,4,10,7,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277303 : Forces 13 101 13 [1,8,12,4,10,7,6,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step277304 : Forces 13 101 13 [1,8,0,4,10,7,6,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step277305 : Forces 13 101 13 [1,8,0,4,10,7,6,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189622 : Forces 13 101 12 [1,8,0,4,10,7,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step277302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277304⟩, True.intro⟩, step277305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189623 : Forces 13 101 12 [1,8,0,4,10,7,6,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step119255 : Forces 13 101 11 [1,8,0,4,10,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step189619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189621⟩, step189622⟩, step189623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189624 : Forces 13 101 12 [1,8,0,4,0,7,6,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189625 : Forces 13 101 12 [1,8,11,4,0,7,6,10,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step277306 : Forces 13 101 13 [1,8,0,4,11,7,6,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277307 : Forces 13 101 13 [1,8,12,4,11,7,6,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277308 : Forces 13 101 13 [1,8,0,4,11,7,6,10,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step277309 : Forces 13 101 13 [1,8,0,4,11,7,6,10,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step189626 : Forces 13 101 12 [1,8,0,4,11,7,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step277306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277308⟩, step277309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277310 : Forces 13 101 13 [1,8,0,4,0,7,6,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277311 : Forces 13 101 13 [1,8,12,4,0,7,6,10,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step277312 : Forces 13 101 13 [1,8,0,4,12,7,6,10,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step277313 : Forces 13 101 13 [1,8,0,4,0,7,6,10,11,12,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step189627 : Forces 13 101 12 [1,8,0,4,0,7,6,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step277310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277311⟩, True.intro⟩, step277312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189628 : Forces 13 101 12 [1,8,0,4,0,7,6,10,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119256 : Forces 13 101 11 [1,8,0,4,0,7,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step189624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189625⟩, True.intro⟩, step189626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189627⟩, step189628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189629 : Forces 13 101 12 [1,8,0,4,0,7,6,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step277314 : Forces 13 101 13 [1,8,11,4,0,7,6,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step277315 : Forces 13 101 13 [1,8,11,4,12,7,6,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step410645 : Forces 13 101 15 [1,8,11,4,0,7,6,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step410646 : Forces 13 101 15 [1,8,11,4,14,7,6,12,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step410647 : Forces 13 101 15 [1,8,11,4,0,7,6,12,10,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step362157 : Forces 13 101 14 [1,8,11,4,0,7,6,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step410645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277316 : Forces 13 101 13 [1,8,11,4,0,7,6,12,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step362157
  decide +kernel

theorem step277317 : Forces 13 101 13 [1,8,11,4,0,7,6,0,10,12,2,3] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step189630 : Forces 13 101 12 [1,8,11,4,0,7,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step277314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277315⟩, True.intro⟩, True.intro⟩, step277316⟩, True.intro⟩, step277317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277318 : Forces 13 101 13 [1,8,0,4,11,7,6,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277319 : Forces 13 101 13 [1,8,12,4,11,7,6,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step277320 : Forces 13 101 13 [1,8,0,4,11,7,6,12,10,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step277321 : Forces 13 101 13 [1,8,0,4,11,7,6,0,10,12,2,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step189631 : Forces 13 101 12 [1,8,0,4,11,7,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step277318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277320⟩, True.intro⟩, step277321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277322 : Forces 13 101 13 [1,8,0,4,0,7,6,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277323 : Forces 13 101 13 [1,8,12,4,0,7,6,11,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step277324 : Forces 13 101 13 [1,8,0,4,12,7,6,11,10,0,2,3] [] Required := by
  refine priced 9998 [(282,p 0x19314918a40c51c628c44718838c2),(141,p 0x19314918a40c51c628c3c618830c2),(281,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step277325 : Forces 13 101 13 [1,8,0,4,0,7,6,11,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189632 : Forces 13 101 12 [1,8,0,4,0,7,6,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step277322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277323⟩, True.intro⟩, step277324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189633 : Forces 13 101 12 [1,8,0,4,0,7,6,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step119257 : Forces 13 101 11 [1,8,0,4,0,7,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step189629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189630⟩, True.intro⟩, step189631⟩, True.intro⟩, True.intro⟩, step189632⟩, True.intro⟩, step189633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189634 : Forces 13 101 12 [1,8,0,4,0,7,6,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step189635 : Forces 13 101 12 [1,8,11,4,0,7,6,0,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189636 : Forces 13 101 12 [1,8,0,4,11,7,6,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step410648 : Forces 13 101 15 [1,8,0,4,0,7,6,11,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step410649 : Forces 13 101 15 [1,8,14,4,0,7,6,11,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step410650 : Forces 13 101 15 [1,8,0,4,14,7,6,11,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step410651 : Forces 13 101 15 [1,8,0,4,0,7,6,11,14,10,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step362158 : Forces 13 101 14 [1,8,0,4,0,7,6,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step410648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410649⟩, True.intro⟩, step410650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277326 : Forces 13 101 13 [1,8,0,4,0,7,6,11,0,10,2,3] [] Required := by
  refine advance 5 7 ?_ step362158
  decide +kernel

theorem step189637 : Forces 13 101 12 [1,8,0,4,0,7,6,11,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277326
  decide +kernel

theorem step410652 : Forces 13 101 15 [1,8,0,4,0,7,6,0,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step410653 : Forces 13 101 15 [1,8,14,4,0,7,6,0,11,10,2,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step410654 : Forces 13 101 15 [1,8,0,4,14,7,6,0,11,10,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step445556 : Forces 13 101 17 [1,8,0,4,0,7,6,14,11,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step445557 : Forces 13 101 17 [1,8,16,4,0,7,6,14,11,10,2,3] [] Required := by
  refine collision 0 3 7 9 25 ?_
  decide +kernel

theorem step445558 : Forces 13 101 17 [1,8,0,4,16,7,6,14,11,10,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step435159 : Forces 13 101 16 [1,8,0,4,0,7,6,14,11,10,2,3] [] Required := by
  refine splitGap ?_ step445556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445557⟩, True.intro⟩, step445558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410655 : Forces 13 101 15 [1,8,0,4,0,7,6,14,11,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435159
  decide +kernel

theorem step362159 : Forces 13 101 14 [1,8,0,4,0,7,6,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step410652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410653⟩, True.intro⟩, step410654⟩, True.intro⟩, True.intro⟩, step410655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277327 : Forces 13 101 13 [1,8,0,4,0,7,6,0,11,10,2,3] [] Required := by
  refine advance 5 7 ?_ step362159
  decide +kernel

theorem step189638 : Forces 13 101 12 [1,8,0,4,0,7,6,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277327
  decide +kernel

theorem step119258 : Forces 13 101 11 [1,8,0,4,0,7,6,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step189634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189635⟩, True.intro⟩, step189636⟩, True.intro⟩, True.intro⟩, step189637⟩, step189638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64740 : Forces 13 101 10 [1,8,0,4,0,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119254⟩, True.intro⟩, step119255⟩, True.intro⟩, True.intro⟩, step119256⟩, step119257⟩, step119258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30568 : Forces 13 101 9 [1,8,0,4,0,7,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64740
  decide +kernel

theorem step64741 : Forces 13 101 10 [1,0,8,4,0,7,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step64742 : Forces 13 101 10 [1,9,8,4,0,7,6,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step64743 : Forces 13 101 10 [1,0,8,4,9,7,6,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step119259 : Forces 13 101 11 [1,0,8,4,0,7,6,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119260 : Forces 13 101 11 [1,10,8,4,0,7,6,9,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step119261 : Forces 13 101 11 [1,0,8,4,10,7,6,9,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step119262 : Forces 13 101 11 [1,0,8,4,0,7,6,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step119263 : Forces 13 101 11 [1,0,8,4,0,7,6,9,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64744 : Forces 13 101 10 [1,0,8,4,0,7,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119260⟩, True.intro⟩, True.intro⟩, step119261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119262⟩, step119263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64745 : Forces 13 101 10 [1,0,8,4,0,7,6,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step64746 : Forces 13 101 10 [1,0,8,4,0,7,6,0,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0xcaa4a0e21061e314818a3122082),(1,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step30569 : Forces 13 101 9 [1,0,8,4,0,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64742⟩, True.intro⟩, True.intro⟩, step64743⟩, True.intro⟩, True.intro⟩, step64744⟩, step64745⟩, step64746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30570 : Forces 13 101 9 [1,0,0,4,8,7,6,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step64747 : Forces 13 101 10 [1,0,0,4,0,7,6,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step189639 : Forces 13 101 12 [1,9,0,4,0,7,6,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189640 : Forces 13 101 12 [1,9,11,4,0,7,6,8,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step189641 : Forces 13 101 12 [1,9,0,4,11,7,6,8,0,0,2,3] [] Required := by
  refine priced 9995 [(235,p 0xcb2625031271693094944a483c618830c2),(941,p 0x196494a04a4e2c418820c2),(353,p 0x6494a418c6)] ?_
  decide +kernel

theorem step277328 : Forces 13 101 13 [1,9,0,4,0,7,6,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277329 : Forces 13 101 13 [1,9,12,4,0,7,6,8,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step277330 : Forces 13 101 13 [1,9,0,4,12,7,6,8,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step277331 : Forces 13 101 13 [1,9,0,4,0,7,6,8,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step189642 : Forces 13 101 12 [1,9,0,4,0,7,6,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step277328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277329⟩, True.intro⟩, step277330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189643 : Forces 13 101 12 [1,9,0,4,0,7,6,8,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step119264 : Forces 13 101 11 [1,9,0,4,0,7,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step189639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189640⟩, True.intro⟩, step189641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189642⟩, step189643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64748 : Forces 13 101 10 [1,9,0,4,0,7,6,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119264
  decide +kernel

theorem step64749 : Forces 13 101 10 [1,0,9,4,0,7,6,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step64750 : Forces 13 101 10 [1,0,0,4,9,7,6,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step64751 : Forces 13 101 10 [1,0,0,4,0,7,6,8,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64752 : Forces 13 101 10 [1,0,0,4,0,7,6,8,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30571 : Forces 13 101 9 [1,0,0,4,0,7,6,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64748⟩, step64749⟩, True.intro⟩, step64750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64751⟩, step64752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30572 : Forces 13 101 9 [1,0,0,4,0,7,6,0,8,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step30573 : Forces 13 101 9 [1,0,0,4,0,7,6,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step14018 : Forces 13 101 8 [1,0,0,4,0,7,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30568⟩, step30569⟩, True.intro⟩, step30570⟩, True.intro⟩, True.intro⟩, step30571⟩, step30572⟩, step30573⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

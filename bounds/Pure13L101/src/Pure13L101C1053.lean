import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34494 : Forces 13 101 9 [1,0,3,0,5,0,7,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step133019 : Forces 13 101 11 [1,8,3,0,5,0,7,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step133020 : Forces 13 101 11 [1,8,3,10,5,0,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step133021 : Forces 13 101 11 [1,8,3,0,5,10,7,0,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step376226 : Forces 13 101 14 [1,8,3,0,5,0,7,10,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step376227 : Forces 13 101 14 [1,8,3,13,5,0,7,10,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step417566 : Forces 13 101 15 [1,8,3,0,5,13,7,10,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417567 : Forces 13 101 15 [1,8,3,14,5,13,7,10,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step438246 : Forces 13 101 16 [1,8,3,0,5,13,7,10,14,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438247 : Forces 13 101 16 [1,8,3,15,5,13,7,10,14,0,4,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step438248 : Forces 13 101 16 [1,8,3,0,5,13,7,10,14,15,4,2] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step417568 : Forces 13 101 15 [1,8,3,0,5,13,7,10,14,0,4,2] [] Required := by
  refine splitGap ?_ step438246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417569 : Forces 13 101 15 [1,8,3,0,5,13,7,10,0,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step376228 : Forces 13 101 14 [1,8,3,0,5,13,7,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step417566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417568⟩, step417569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417570 : Forces 13 101 15 [1,8,3,0,5,0,7,10,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417571 : Forces 13 101 15 [1,8,3,14,5,0,7,10,13,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step438249 : Forces 13 101 16 [1,8,3,0,5,14,7,10,13,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438250 : Forces 13 101 16 [1,8,3,15,5,14,7,10,13,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step438251 : Forces 13 101 16 [1,8,3,0,5,14,7,10,13,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step417572 : Forces 13 101 15 [1,8,3,0,5,14,7,10,13,0,4,2] [] Required := by
  refine splitGap ?_ step438249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438252 : Forces 13 101 16 [1,8,3,0,5,0,7,10,13,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438253 : Forces 13 101 16 [1,8,3,15,5,0,7,10,13,14,4,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step438254 : Forces 13 101 16 [1,8,3,0,5,15,7,10,13,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step417573 : Forces 13 101 15 [1,8,3,0,5,0,7,10,13,14,4,2] [] Required := by
  refine splitGap ?_ step438252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438253⟩, True.intro⟩, step438254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376229 : Forces 13 101 14 [1,8,3,0,5,0,7,10,13,0,4,2] [] Required := by
  refine splitGap ?_ step417570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417571⟩, True.intro⟩, step417572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376230 : Forces 13 101 14 [1,8,3,0,5,0,7,10,0,13,4,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step301563 : Forces 13 101 13 [1,8,3,0,5,0,7,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step376226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376227⟩, True.intro⟩, step376228⟩, True.intro⟩, True.intro⟩, step376229⟩, step376230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209301 : Forces 13 101 12 [1,8,3,0,5,0,7,10,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301563
  decide +kernel

theorem step133022 : Forces 13 101 11 [1,8,3,0,5,0,7,10,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209301
  decide +kernel

theorem step376231 : Forces 13 101 14 [1,8,3,0,5,0,7,0,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step376232 : Forces 13 101 14 [1,8,3,13,5,0,7,0,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step417574 : Forces 13 101 15 [1,8,3,0,5,13,7,0,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417575 : Forces 13 101 15 [1,8,3,14,5,13,7,0,10,0,4,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step438255 : Forces 13 101 16 [1,8,3,0,5,13,7,14,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438256 : Forces 13 101 16 [1,8,3,15,5,13,7,14,10,0,4,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step438257 : Forces 13 101 16 [1,8,3,0,5,13,7,14,10,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step417576 : Forces 13 101 15 [1,8,3,0,5,13,7,14,10,0,4,2] [] Required := by
  refine splitGap ?_ step438255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417577 : Forces 13 101 15 [1,8,3,0,5,13,7,0,10,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step376233 : Forces 13 101 14 [1,8,3,0,5,13,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step417574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417576⟩, True.intro⟩, step417577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417578 : Forces 13 101 15 [1,8,3,0,5,0,7,13,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417579 : Forces 13 101 15 [1,8,3,14,5,0,7,13,10,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step438258 : Forces 13 101 16 [1,8,3,0,5,14,7,13,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438259 : Forces 13 101 16 [1,8,3,15,5,14,7,13,10,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step438260 : Forces 13 101 16 [1,8,3,0,5,14,7,13,10,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step417580 : Forces 13 101 15 [1,8,3,0,5,14,7,13,10,0,4,2] [] Required := by
  refine splitGap ?_ step438258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417581 : Forces 13 101 15 [1,8,3,0,5,0,7,13,10,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step376234 : Forces 13 101 14 [1,8,3,0,5,0,7,13,10,0,4,2] [] Required := by
  refine splitGap ?_ step417578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417579⟩, True.intro⟩, step417580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376235 : Forces 13 101 14 [1,8,3,0,5,0,7,0,10,13,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step301564 : Forces 13 101 13 [1,8,3,0,5,0,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step376231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376232⟩, True.intro⟩, step376233⟩, True.intro⟩, step376234⟩, True.intro⟩, step376235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209302 : Forces 13 101 12 [1,8,3,0,5,0,7,0,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301564
  decide +kernel

theorem step133023 : Forces 13 101 11 [1,8,3,0,5,0,7,0,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209302
  decide +kernel

theorem step133024 : Forces 13 101 11 [1,8,3,0,5,0,7,0,0,10,4,2] [] Required := by
  refine priced 4 [(1,p 0x2a990838f1cc5162906),(1,p 0x264210)] ?_
  decide +kernel

theorem step73592 : Forces 13 101 10 [1,8,3,0,5,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step133019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133020⟩, True.intro⟩, step133021⟩, True.intro⟩, step133022⟩, step133023⟩, step133024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34495 : Forces 13 101 9 [1,8,3,0,5,0,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73592
  decide +kernel

theorem step34496 : Forces 13 101 9 [1,0,3,8,5,0,7,0,0,0,4,2] [] Required := by
  refine priced 10000 [(294,p 0x32cb2620e4c9314418820c31a3082),(392,p 0x19653250722398a18c4122082),(392,p 0xcb2992838f18c5122082),(589,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step73593 : Forces 13 101 10 [1,0,3,0,5,8,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step73594 : Forces 13 101 10 [1,9,3,0,5,8,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step73595 : Forces 13 101 10 [1,0,3,9,5,8,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step133025 : Forces 13 101 11 [1,0,3,0,5,8,7,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step133026 : Forces 13 101 11 [1,10,3,0,5,8,7,9,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step133027 : Forces 13 101 11 [1,0,3,10,5,8,7,9,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step209303 : Forces 13 101 12 [1,0,3,0,5,8,7,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209304 : Forces 13 101 12 [1,11,3,0,5,8,7,9,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step209305 : Forces 13 101 12 [1,0,3,11,5,8,7,9,10,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step209306 : Forces 13 101 12 [1,0,3,0,5,8,7,9,10,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step133028 : Forces 13 101 11 [1,0,3,0,5,8,7,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step209303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209304⟩, True.intro⟩, step209305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133029 : Forces 13 101 11 [1,0,3,0,5,8,7,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step73596 : Forces 13 101 10 [1,0,3,0,5,8,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step133025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133026⟩, True.intro⟩, step133027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133028⟩, step133029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133030 : Forces 13 101 11 [1,0,3,0,5,8,7,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133031 : Forces 13 101 11 [1,10,3,0,5,8,7,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step133032 : Forces 13 101 11 [1,0,3,10,5,8,7,0,9,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step209307 : Forces 13 101 12 [1,0,3,0,5,8,7,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209308 : Forces 13 101 12 [1,11,3,0,5,8,7,10,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step209309 : Forces 13 101 12 [1,0,3,11,5,8,7,10,9,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step209310 : Forces 13 101 12 [1,0,3,0,5,8,7,10,9,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step133033 : Forces 13 101 11 [1,0,3,0,5,8,7,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step209307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209308⟩, True.intro⟩, step209309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133034 : Forces 13 101 11 [1,0,3,0,5,8,7,0,9,10,4,2] [] Required := by
  refine priced 10001 [(366,p 0x324a0e250610828d1883122082),(732,p 0xa90838d14830e1882),(243,p 0x990838d14830e1882),(732,p 0x990838b10830e1882),(244,p 0x25080e1882)] ?_
  decide +kernel

theorem step73597 : Forces 13 101 10 [1,0,3,0,5,8,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step133030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133031⟩, True.intro⟩, step133032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133033⟩, True.intro⟩, step133034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73598 : Forces 13 101 10 [1,0,3,0,5,8,7,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step34497 : Forces 13 101 9 [1,0,3,0,5,8,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step73593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73594⟩, True.intro⟩, step73595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73596⟩, step73597⟩, step73598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73599 : Forces 13 101 10 [1,0,3,0,5,0,7,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step209311 : Forces 13 101 12 [1,9,3,0,5,0,7,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step209312 : Forces 13 101 12 [1,9,3,11,5,0,7,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step417582 : Forces 13 101 15 [1,9,3,0,5,11,7,8,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step417583 : Forces 13 101 15 [1,9,3,14,5,11,7,8,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step449831 : Forces 13 101 18 [1,9,3,0,5,11,7,8,14,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449832 : Forces 13 101 18 [1,9,3,17,5,11,7,8,14,0,4,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step449833 : Forces 13 101 18 [1,9,3,0,5,11,7,8,14,17,4,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step446492 : Forces 13 101 17 [1,9,3,0,5,11,7,8,14,0,4,2] [] Required := by
  refine splitGap ?_ step449831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438261 : Forces 13 101 16 [1,9,3,0,5,11,7,8,14,0,4,2] [] Required := by
  refine advance 4 6 ?_ step446492
  decide +kernel

theorem step417584 : Forces 13 101 15 [1,9,3,0,5,11,7,8,14,0,4,2] [] Required := by
  refine advance 6 8 ?_ step438261
  decide +kernel

theorem step417585 : Forces 13 101 15 [1,9,3,0,5,11,7,8,0,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step376236 : Forces 13 101 14 [1,9,3,0,5,11,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step417582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417584⟩, step417585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301565 : Forces 13 101 13 [1,9,3,0,5,11,7,8,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376236
  decide +kernel

theorem step209313 : Forces 13 101 12 [1,9,3,0,5,11,7,8,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301565
  decide +kernel

theorem step417586 : Forces 13 101 15 [1,9,3,0,5,0,7,8,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417587 : Forces 13 101 15 [1,9,3,14,5,0,7,8,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step417588 : Forces 13 101 15 [1,9,3,0,5,14,7,8,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step446493 : Forces 13 101 17 [1,9,3,0,5,0,7,8,11,14,4,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446494 : Forces 13 101 17 [1,9,3,16,5,0,7,8,11,14,4,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step446495 : Forces 13 101 17 [1,9,3,0,5,16,7,8,11,14,4,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step438262 : Forces 13 101 16 [1,9,3,0,5,0,7,8,11,14,4,2] [] Required := by
  refine splitGap ?_ step446493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446494⟩, True.intro⟩, step446495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417589 : Forces 13 101 15 [1,9,3,0,5,0,7,8,11,14,4,2] [] Required := by
  refine advance 6 8 ?_ step438262
  decide +kernel

theorem step376237 : Forces 13 101 14 [1,9,3,0,5,0,7,8,11,0,4,2] [] Required := by
  refine splitGap ?_ step417586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417587⟩, True.intro⟩, step417588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301566 : Forces 13 101 13 [1,9,3,0,5,0,7,8,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376237
  decide +kernel

theorem step209314 : Forces 13 101 12 [1,9,3,0,5,0,7,8,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301566
  decide +kernel

theorem step209315 : Forces 13 101 12 [1,9,3,0,5,0,7,8,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step133035 : Forces 13 101 11 [1,9,3,0,5,0,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step209311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209312⟩, True.intro⟩, step209313⟩, True.intro⟩, True.intro⟩, step209314⟩, step209315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73600 : Forces 13 101 10 [1,9,3,0,5,0,7,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133035
  decide +kernel

theorem step73601 : Forces 13 101 10 [1,0,3,9,5,0,7,8,0,0,4,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step133036 : Forces 13 101 11 [1,0,3,0,5,9,7,8,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step133037 : Forces 13 101 11 [1,10,3,0,5,9,7,8,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step133038 : Forces 13 101 11 [1,0,3,10,5,9,7,8,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step209316 : Forces 13 101 12 [1,0,3,0,5,9,7,8,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209317 : Forces 13 101 12 [1,11,3,0,5,9,7,8,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step209318 : Forces 13 101 12 [1,0,3,11,5,9,7,8,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step209319 : Forces 13 101 12 [1,0,3,0,5,9,7,8,10,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step133039 : Forces 13 101 11 [1,0,3,0,5,9,7,8,10,0,4,2] [] Required := by
  refine splitGap ?_ step209316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209317⟩, True.intro⟩, step209318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133040 : Forces 13 101 11 [1,0,3,0,5,9,7,8,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step73602 : Forces 13 101 10 [1,0,3,0,5,9,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step133036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133037⟩, True.intro⟩, step133038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133039⟩, step133040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133041 : Forces 13 101 11 [1,0,3,0,5,0,7,8,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step301567 : Forces 13 101 13 [1,10,3,0,5,0,7,8,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step301568 : Forces 13 101 13 [1,10,3,12,5,0,7,8,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step301569 : Forces 13 101 13 [1,10,3,0,5,12,7,8,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step301570 : Forces 13 101 13 [1,10,3,0,5,0,7,8,9,12,4,2] [] Required := by
  refine priced 8 [(1,p 0x4c831458a41852082902)] ?_
  decide +kernel

theorem step209320 : Forces 13 101 12 [1,10,3,0,5,0,7,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step301567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301568⟩, True.intro⟩, step301569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133042 : Forces 13 101 11 [1,10,3,0,5,0,7,8,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209320
  decide +kernel

theorem step133043 : Forces 13 101 11 [1,0,3,10,5,0,7,8,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step133044 : Forces 13 101 11 [1,0,3,0,5,10,7,8,9,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step133045 : Forces 13 101 11 [1,0,3,0,5,0,7,8,9,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73603 : Forces 13 101 10 [1,0,3,0,5,0,7,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step133041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133042⟩, True.intro⟩, step133043⟩, True.intro⟩, step133044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73604 : Forces 13 101 10 [1,0,3,0,5,0,7,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step34498 : Forces 13 101 9 [1,0,3,0,5,0,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step73599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73600⟩, True.intro⟩, step73601⟩, True.intro⟩, step73602⟩, True.intro⟩, True.intro⟩, step73603⟩, step73604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73605 : Forces 13 101 10 [1,0,3,0,5,0,7,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209321 : Forces 13 101 12 [1,9,3,0,5,0,7,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209322 : Forces 13 101 12 [1,9,3,11,5,0,7,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417590 : Forces 13 101 15 [1,9,3,0,5,11,7,0,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417591 : Forces 13 101 15 [1,9,3,14,5,11,7,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438263 : Forces 13 101 16 [1,9,3,0,5,11,7,14,8,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438264 : Forces 13 101 16 [1,9,3,15,5,11,7,14,8,0,4,2] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step438265 : Forces 13 101 16 [1,9,3,0,5,11,7,14,8,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step417592 : Forces 13 101 15 [1,9,3,0,5,11,7,14,8,0,4,2] [] Required := by
  refine splitGap ?_ step438263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417593 : Forces 13 101 15 [1,9,3,0,5,11,7,0,8,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step376238 : Forces 13 101 14 [1,9,3,0,5,11,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step417590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417592⟩, True.intro⟩, step417593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301571 : Forces 13 101 13 [1,9,3,0,5,11,7,0,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376238
  decide +kernel

theorem step209323 : Forces 13 101 12 [1,9,3,0,5,11,7,0,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301571
  decide +kernel

theorem step417594 : Forces 13 101 15 [1,9,3,0,5,0,7,11,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417595 : Forces 13 101 15 [1,9,3,14,5,0,7,11,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step417596 : Forces 13 101 15 [1,9,3,0,5,14,7,11,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step417597 : Forces 13 101 15 [1,9,3,0,5,0,7,11,8,14,4,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step376239 : Forces 13 101 14 [1,9,3,0,5,0,7,11,8,0,4,2] [] Required := by
  refine splitGap ?_ step417594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417595⟩, True.intro⟩, step417596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301572 : Forces 13 101 13 [1,9,3,0,5,0,7,11,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376239
  decide +kernel

theorem step209324 : Forces 13 101 12 [1,9,3,0,5,0,7,11,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301572
  decide +kernel

theorem step209325 : Forces 13 101 12 [1,9,3,0,5,0,7,0,8,11,4,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step133046 : Forces 13 101 11 [1,9,3,0,5,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step209321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209322⟩, True.intro⟩, step209323⟩, True.intro⟩, step209324⟩, True.intro⟩, step209325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73606 : Forces 13 101 10 [1,9,3,0,5,0,7,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133046
  decide +kernel

theorem step73607 : Forces 13 101 10 [1,0,3,9,5,0,7,0,8,0,4,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step133047 : Forces 13 101 11 [1,0,3,0,5,9,7,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133048 : Forces 13 101 11 [1,10,3,0,5,9,7,0,8,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step133049 : Forces 13 101 11 [1,0,3,10,5,9,7,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step209326 : Forces 13 101 12 [1,0,3,0,5,9,7,10,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209327 : Forces 13 101 12 [1,11,3,0,5,9,7,10,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step209328 : Forces 13 101 12 [1,0,3,11,5,9,7,10,8,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step209329 : Forces 13 101 12 [1,0,3,0,5,9,7,10,8,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step133050 : Forces 13 101 11 [1,0,3,0,5,9,7,10,8,0,4,2] [] Required := by
  refine splitGap ?_ step209326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209327⟩, True.intro⟩, step209328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133051 : Forces 13 101 11 [1,0,3,0,5,9,7,0,8,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step73608 : Forces 13 101 10 [1,0,3,0,5,9,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step133047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133048⟩, True.intro⟩, step133049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133050⟩, True.intro⟩, step133051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133052 : Forces 13 101 11 [1,0,3,0,5,0,7,9,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step301573 : Forces 13 101 13 [1,10,3,0,5,0,7,9,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step301574 : Forces 13 101 13 [1,10,3,12,5,0,7,9,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step301575 : Forces 13 101 13 [1,10,3,0,5,12,7,9,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step301576 : Forces 13 101 13 [1,10,3,0,5,0,7,9,8,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step209330 : Forces 13 101 12 [1,10,3,0,5,0,7,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step301573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301574⟩, True.intro⟩, step301575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133053 : Forces 13 101 11 [1,10,3,0,5,0,7,9,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209330
  decide +kernel

theorem step133054 : Forces 13 101 11 [1,0,3,10,5,0,7,9,8,0,4,2] [] Required := by
  refine priced 10001 [(268,p 0x64c52462904c831439881cc3162882),(357,p 0x326292314826418a1cc4162882),(268,p 0x326292294826418a1cc4162882),(357,p 0x19314914a40f1cc5162882)] ?_
  decide +kernel

theorem step133055 : Forces 13 101 11 [1,0,3,0,5,10,7,9,8,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step133056 : Forces 13 101 11 [1,0,3,0,5,0,7,9,8,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step73609 : Forces 13 101 10 [1,0,3,0,5,0,7,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step133052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133053⟩, True.intro⟩, step133054⟩, True.intro⟩, step133055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73610 : Forces 13 101 10 [1,0,3,0,5,0,7,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34499 : Forces 13 101 9 [1,0,3,0,5,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step73605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73606⟩, True.intro⟩, step73607⟩, True.intro⟩, step73608⟩, True.intro⟩, step73609⟩, True.intro⟩, step73610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73611 : Forces 13 101 10 [1,0,3,0,5,0,7,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73612 : Forces 13 101 10 [1,9,3,0,5,0,7,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step73613 : Forces 13 101 10 [1,0,3,9,5,0,7,0,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step73614 : Forces 13 101 10 [1,0,3,0,5,9,7,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step133057 : Forces 13 101 11 [1,0,3,0,5,0,7,9,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step133058 : Forces 13 101 11 [1,10,3,0,5,0,7,9,0,8,4,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step133059 : Forces 13 101 11 [1,0,3,10,5,0,7,9,0,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step133060 : Forces 13 101 11 [1,0,3,0,5,10,7,9,0,8,4,2] [] Required := by
  refine priced 16 [(1,p 0x19292812938b14830e1882),(3,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step133061 : Forces 13 101 11 [1,0,3,0,5,0,7,9,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73615 : Forces 13 101 10 [1,0,3,0,5,0,7,9,0,8,4,2] [] Required := by
  refine splitGap ?_ step133057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133058⟩, True.intro⟩, step133059⟩, True.intro⟩, step133060⟩, True.intro⟩, True.intro⟩, step133061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73616 : Forces 13 101 10 [1,0,3,0,5,0,7,0,9,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34500 : Forces 13 101 9 [1,0,3,0,5,0,7,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step73611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73612⟩, True.intro⟩, step73613⟩, True.intro⟩, step73614⟩, True.intro⟩, step73615⟩, step73616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15424 : Forces 13 101 8 [1,0,3,0,5,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34495⟩, True.intro⟩, step34496⟩, True.intro⟩, step34497⟩, True.intro⟩, step34498⟩, step34499⟩, step34500⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

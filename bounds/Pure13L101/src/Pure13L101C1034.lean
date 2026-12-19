import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step15056 : Forces 13 101 8 [1,0,3,0,5,0,4,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step15057 : Forces 13 101 8 [1,7,3,0,5,0,4,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15058 : Forces 13 101 8 [1,0,3,7,5,0,4,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step15059 : Forces 13 101 8 [1,0,3,0,5,7,4,0,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x32caa4a0e250612828f1c83162882),(714,p 0x32ca64a0e210610828d14830e1882),(715,p 0xcaa990838b10830e1882),(357,p 0x55321080e1882)] ?_
  decide +kernel

theorem step73082 : Forces 13 101 10 [1,0,3,0,5,0,4,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step417409 : Forces 13 101 15 [1,9,3,0,5,0,4,7,0,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step417410 : Forces 13 101 15 [1,9,3,14,5,0,4,7,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step417411 : Forces 13 101 15 [1,9,3,0,5,14,4,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xca64a502527162906),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step438067 : Forces 13 101 16 [1,9,3,0,5,0,4,7,14,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438068 : Forces 13 101 16 [1,9,3,15,5,0,4,7,14,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step438069 : Forces 13 101 16 [1,9,3,0,5,15,4,7,14,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x314a162906),(1,p 0x5294)] ?_
  decide +kernel

theorem step438070 : Forces 13 101 16 [1,9,3,0,5,0,4,7,14,15,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step417412 : Forces 13 101 15 [1,9,3,0,5,0,4,7,14,0,6,2] [] Required := by
  refine splitGap ?_ step438067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438068⟩, True.intro⟩, step438069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438071 : Forces 13 101 16 [1,9,3,0,5,0,4,7,0,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438072 : Forces 13 101 16 [1,9,3,15,5,0,4,7,0,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step438073 : Forces 13 101 16 [1,9,3,0,5,15,4,7,0,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step438074 : Forces 13 101 16 [1,9,3,0,5,0,4,7,15,14,6,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step417413 : Forces 13 101 15 [1,9,3,0,5,0,4,7,0,14,6,2] [] Required := by
  refine splitGap ?_ step438071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438072⟩, True.intro⟩, step438073⟩, True.intro⟩, True.intro⟩, step438074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376067 : Forces 13 101 14 [1,9,3,0,5,0,4,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step417409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417410⟩, True.intro⟩, step417411⟩, True.intro⟩, True.intro⟩, step417412⟩, step417413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301412 : Forces 13 101 13 [1,9,3,0,5,0,4,7,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376067
  decide +kernel

theorem step209046 : Forces 13 101 12 [1,9,3,0,5,0,4,7,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301412
  decide +kernel

theorem step132608 : Forces 13 101 11 [1,9,3,0,5,0,4,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step209046
  decide +kernel

theorem step73083 : Forces 13 101 10 [1,9,3,0,5,0,4,7,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step132608
  decide +kernel

theorem step73084 : Forces 13 101 10 [1,0,3,9,5,0,4,7,0,0,6,2] [] Required := by
  refine priced 10003 [(391,p 0x1964c4a0624e44831439881cc3162882),(625,p 0x1964a4a04a4e448314398818c3162882),(234,p 0xca64a5018c60e1882),(234,p 0xaa64a5018c60e1882)] ?_
  decide +kernel

theorem step73085 : Forces 13 101 10 [1,0,3,0,5,9,4,7,0,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x1964c4a0624e292612929120831a3082),(926,p 0x655252812938b14830e1882),(556,p 0x655252812938b10830e1882),(185,p 0x653252812938b10830e1882),(370,p 0x32992940b10830e1882)] ?_
  decide +kernel

theorem step73086 : Forces 13 101 10 [1,0,3,0,5,0,4,7,9,0,6,2] [] Required := by
  refine priced 10002 [(811,p 0x19314918a40c51c992628f1883162882),(270,p 0xa52878e628b14830e1882)] ?_
  decide +kernel

theorem step132609 : Forces 13 101 11 [1,0,3,0,5,0,4,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132610 : Forces 13 101 11 [1,10,3,0,5,0,4,7,0,9,6,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step132611 : Forces 13 101 11 [1,0,3,10,5,0,4,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step132612 : Forces 13 101 11 [1,0,3,0,5,10,4,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step132613 : Forces 13 101 11 [1,0,3,0,5,0,4,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step73087 : Forces 13 101 10 [1,0,3,0,5,0,4,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step132609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132610⟩, True.intro⟩, step132611⟩, True.intro⟩, step132612⟩, True.intro⟩, True.intro⟩, step132613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34018 : Forces 13 101 9 [1,0,3,0,5,0,4,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step73082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73083⟩, True.intro⟩, step73084⟩, True.intro⟩, step73085⟩, True.intro⟩, True.intro⟩, step73086⟩, step73087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15060 : Forces 13 101 8 [1,0,3,0,5,0,4,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34018
  decide +kernel

theorem step73088 : Forces 13 101 10 [1,0,3,0,5,0,4,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209047 : Forces 13 101 12 [1,9,3,0,5,0,4,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209048 : Forces 13 101 12 [1,9,3,11,5,0,4,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417414 : Forces 13 101 15 [1,9,3,0,5,11,4,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417415 : Forces 13 101 15 [1,9,3,14,5,11,4,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449803 : Forces 13 101 18 [1,9,3,0,5,11,4,14,7,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449804 : Forces 13 101 18 [1,9,3,17,5,11,4,14,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step449805 : Forces 13 101 18 [1,9,3,0,5,11,4,14,7,17,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step446378 : Forces 13 101 17 [1,9,3,0,5,11,4,14,7,0,6,2] [] Required := by
  refine splitGap ?_ step449803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438075 : Forces 13 101 16 [1,9,3,0,5,11,4,14,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step446378
  decide +kernel

theorem step417416 : Forces 13 101 15 [1,9,3,0,5,11,4,14,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step438075
  decide +kernel

theorem step417417 : Forces 13 101 15 [1,9,3,0,5,11,4,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step376068 : Forces 13 101 14 [1,9,3,0,5,11,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step417414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417416⟩, True.intro⟩, step417417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301413 : Forces 13 101 13 [1,9,3,0,5,11,4,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376068
  decide +kernel

theorem step209049 : Forces 13 101 12 [1,9,3,0,5,11,4,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301413
  decide +kernel

theorem step417418 : Forces 13 101 15 [1,9,3,0,5,0,4,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417419 : Forces 13 101 15 [1,9,3,14,5,0,4,11,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step417420 : Forces 13 101 15 [1,9,3,0,5,14,4,11,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step417421 : Forces 13 101 15 [1,9,3,0,5,0,4,11,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step376069 : Forces 13 101 14 [1,9,3,0,5,0,4,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step417418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417419⟩, True.intro⟩, step417420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301414 : Forces 13 101 13 [1,9,3,0,5,0,4,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376069
  decide +kernel

theorem step209050 : Forces 13 101 12 [1,9,3,0,5,0,4,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301414
  decide +kernel

theorem step209051 : Forces 13 101 12 [1,9,3,0,5,0,4,0,7,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step132614 : Forces 13 101 11 [1,9,3,0,5,0,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step209047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209048⟩, True.intro⟩, step209049⟩, True.intro⟩, step209050⟩, True.intro⟩, step209051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73089 : Forces 13 101 10 [1,9,3,0,5,0,4,0,7,0,6,2] [] Required := by
  refine advance 0 2 ?_ step132614
  decide +kernel

theorem step73090 : Forces 13 101 10 [1,0,3,9,5,0,4,0,7,0,6,2] [] Required := by
  refine priced 10002 [(682,p 0xc98a499250726418a1cc4162882),(227,p 0xc98a493250722398a18c4162882),(227,p 0xc98a493250722398a18c4122082),(228,p 0x64b524992838f1cc5122082)] ?_
  decide +kernel

theorem step132615 : Forces 13 101 11 [1,0,3,0,5,9,4,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132616 : Forces 13 101 11 [1,10,3,0,5,9,4,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step132617 : Forces 13 101 11 [1,0,3,10,5,9,4,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step132618 : Forces 13 101 11 [1,0,3,0,5,9,4,10,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step132619 : Forces 13 101 11 [1,0,3,0,5,9,4,0,7,10,6,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step73091 : Forces 13 101 10 [1,0,3,0,5,9,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step132615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132616⟩, True.intro⟩, step132617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132618⟩, True.intro⟩, step132619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73092 : Forces 13 101 10 [1,0,3,0,5,0,4,9,7,0,6,2] [] Required := by
  refine priced 10002 [(811,p 0x19314918a40c51c992628f1883162882),(270,p 0xa52878e628b14830e1882)] ?_
  decide +kernel

theorem step73093 : Forces 13 101 10 [1,0,3,0,5,0,4,0,7,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34019 : Forces 13 101 9 [1,0,3,0,5,0,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step73088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73089⟩, True.intro⟩, step73090⟩, True.intro⟩, step73091⟩, True.intro⟩, step73092⟩, True.intro⟩, step73093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15061 : Forces 13 101 8 [1,0,3,0,5,0,4,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34019
  decide +kernel

theorem step73094 : Forces 13 101 10 [1,0,3,0,5,0,4,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step73095 : Forces 13 101 10 [1,9,3,0,5,0,4,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step73096 : Forces 13 101 10 [1,0,3,9,5,0,4,0,0,7,6,2] [] Required := by
  refine priced 10000 [(48,p 0xcb25a0e549314418820c31a3082),(104,p 0xcb25a0e54931439881cc31a3082),(48,p 0xcb25a0e54831439881cc31a3082),(19,p 0xcb25a0e44831439881cc3162882),(200,p 0xcb25a0e448314318818c3162882),(200,p 0xcb2520e448314318818c3162882),(19,p 0xcae520e448314318818c3162882),(19,p 0x657210722398a18c4162882),(57,p 0x32b9083911cc5122082),(38,p 0x32a9083911cc5122082),(19,p 0x2aa90839118c5122082),(915,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step73097 : Forces 13 101 10 [1,0,3,0,5,9,4,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step73098 : Forces 13 101 10 [1,0,3,0,5,0,4,9,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step73099 : Forces 13 101 10 [1,0,3,0,5,0,4,0,9,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34020 : Forces 13 101 9 [1,0,3,0,5,0,4,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step73094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73095⟩, True.intro⟩, step73096⟩, True.intro⟩, step73097⟩, True.intro⟩, step73098⟩, step73099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15062 : Forces 13 101 8 [1,0,3,0,5,0,4,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step34020
  decide +kernel

theorem step6954 : Forces 13 101 7 [1,0,3,0,5,0,4,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step15056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15057⟩, True.intro⟩, step15058⟩, True.intro⟩, step15059⟩, True.intro⟩, step15060⟩, step15061⟩, step15062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6955 : Forces 13 101 7 [1,0,3,0,0,5,4,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f1483162882),(1,p 0x196594c941c420c3cd1083122082),(1,p 0x32ca6990838d14840e1882)] ?_
  decide +kernel

theorem step6956 : Forces 13 101 7 [1,6,3,0,0,5,4,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 9 ?_
  decide +kernel

theorem step6957 : Forces 13 101 7 [1,0,3,6,0,5,4,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 9 ?_
  decide +kernel

theorem step6958 : Forces 13 101 7 [1,0,3,0,6,5,4,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step6959 : Forces 13 101 7 [1,0,3,0,0,5,4,6,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step15063 : Forces 13 101 8 [1,0,3,0,0,5,4,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step15064 : Forces 13 101 8 [1,7,3,0,0,5,4,0,6,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x6593149264a0e25061e68a41842082102),(715,p 0x6592949264a0e25061e58841842082102),(1428,p 0xcaa529221081a2108)] ?_
  decide +kernel

theorem step15065 : Forces 13 101 8 [1,0,3,7,0,5,4,0,6,0,0,2] [] Required := by
  refine priced 10002 [(502,p 0x65931492a4a0e25061e39481ca3122082),(114,p 0x32c98a493250712830f18a4122082),(937,p 0x32c98a493250710830f18a4122082),(114,p 0x3252944c941c420c18a5122082),(68,p 0x19294a26420e),(114,p 0x316b26420e),(46,p 0x62d6)] ?_
  decide +kernel

theorem step15066 : Forces 13 101 8 [1,0,3,0,7,5,4,0,6,0,0,2] [] Required := by
  refine priced 10001 [(429,p 0x659314932620e290614828f1c831a3082),(285,p 0x65931492e520e250612828f1c831a3082),(715,p 0x65529490e1882)] ?_
  decide +kernel

theorem step15067 : Forces 13 101 8 [1,0,3,0,0,5,4,7,6,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step15068 : Forces 13 101 8 [1,0,3,0,0,5,4,0,6,7,0,2] [] Required := by
  refine priced 100 [(4,p 0x64c5a862d254a41c4a0c44d1883122082),(7,p 0x64c5a862d254941c4a0c3cd1883122082),(5,p 0x3262d4316926420e3c910830e1882),(2,p 0x18b58d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step15069 : Forces 13 101 8 [1,0,3,0,0,5,4,0,6,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step6960 : Forces 13 101 7 [1,0,3,0,0,5,4,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step15063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15064⟩, True.intro⟩, step15065⟩, step15066⟩, True.intro⟩, True.intro⟩, step15067⟩, True.intro⟩, step15068⟩, step15069⟩, True.intro⟩
  decide +kernel

theorem step6961 : Forces 13 101 7 [1,0,3,0,0,5,4,0,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step15070 : Forces 13 101 8 [1,0,3,0,0,5,4,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step15071 : Forces 13 101 8 [1,7,3,0,0,5,4,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15072 : Forces 13 101 8 [1,0,3,7,0,5,4,0,0,0,6,2] [] Required := by
  refine priced 10000 [(288,p 0x32caa4a0e25062239481ca3122082),(481,p 0x32ca64a0e25061e314814a3122082),(289,p 0x19653250710830f18a4122082),(480,p 0x195d3250710830f18a4122082),(193,p 0x65344841c420c18a50e1882),(384,p 0xa5284210)] ?_
  decide +kernel

theorem step15073 : Forces 13 101 8 [1,0,3,0,7,5,4,0,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x32caa4a0e250612828f1c83162882),(714,p 0x32ca64a0e210610828d14830e1882),(715,p 0xcaa990838b10830e1882),(357,p 0x55321080e1882)] ?_
  decide +kernel

theorem step15074 : Forces 13 101 8 [1,0,3,0,0,5,4,7,0,0,6,2] [] Required := by
  refine priced 10003 [(92,p 0x32c98940c49c624c4d120831e3882),(917,p 0x32c94940949c4a4c44d1483122082),(230,p 0xca64a503c91083122082),(206,p 0xca64a503c910830e1882),(229,p 0x324a5234910830e1882),(69,p 0x62942c910830e1882)] ?_
  decide +kernel

theorem step132620 : Forces 13 101 11 [1,0,3,0,0,5,4,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step301415 : Forces 13 101 13 [1,10,3,0,0,5,4,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step301416 : Forces 13 101 13 [1,10,3,12,0,5,4,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c3c52902946),(1,p 0x3252924c941c420c3c52902946)] ?_
  decide +kernel

theorem step438076 : Forces 13 101 16 [1,10,3,0,12,5,4,0,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438077 : Forces 13 101 16 [1,10,3,15,12,5,4,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step446379 : Forces 13 101 17 [1,10,3,0,12,5,4,15,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446380 : Forces 13 101 17 [1,10,3,16,12,5,4,15,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step446381 : Forces 13 101 17 [1,10,3,0,12,5,4,15,7,16,6,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step438078 : Forces 13 101 16 [1,10,3,0,12,5,4,15,7,0,6,2] [] Required := by
  refine splitGap ?_ step446379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438079 : Forces 13 101 16 [1,10,3,0,12,5,4,0,7,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step417422 : Forces 13 101 15 [1,10,3,0,12,5,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step438076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438078⟩, True.intro⟩, step438079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376070 : Forces 13 101 14 [1,10,3,0,12,5,4,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step417422
  decide +kernel

theorem step301417 : Forces 13 101 13 [1,10,3,0,12,5,4,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step376070
  decide +kernel

theorem step301418 : Forces 13 101 13 [1,10,3,0,0,5,4,12,7,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1931492268a41842082102),(455,p 0x1931491e68841842082102),(454,p 0x64a5247922106)] ?_
  decide +kernel

theorem step301419 : Forces 13 101 13 [1,10,3,0,0,5,4,0,7,12,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e21061e58841842082102),(1666,p 0x21081a2108)] ?_
  decide +kernel

theorem step209052 : Forces 13 101 12 [1,10,3,0,0,5,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step301415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301416⟩, step301417⟩, True.intro⟩, True.intro⟩, step301418⟩, True.intro⟩, step301419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132621 : Forces 13 101 11 [1,10,3,0,0,5,4,0,7,0,6,2] [] Required := by
  refine advance 0 2 ?_ step209052
  decide +kernel

theorem step132622 : Forces 13 101 11 [1,0,3,10,0,5,4,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step209053 : Forces 13 101 12 [1,0,3,0,10,5,4,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step209054 : Forces 13 101 12 [1,11,3,0,10,5,4,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step209055 : Forces 13 101 12 [1,0,3,11,10,5,4,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step209056 : Forces 13 101 12 [1,0,3,0,10,5,4,11,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step209057 : Forces 13 101 12 [1,0,3,0,10,5,4,0,7,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step132623 : Forces 13 101 11 [1,0,3,0,10,5,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step209053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209054⟩, True.intro⟩, step209055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209056⟩, True.intro⟩, step209057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132624 : Forces 13 101 11 [1,0,3,0,0,5,4,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x3262923cb1483122082),(1,p 0x3252923cb14830e1882)] ?_
  decide +kernel

theorem step132625 : Forces 13 101 11 [1,0,3,0,0,5,4,0,7,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step73100 : Forces 13 101 10 [1,0,3,0,0,5,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step132620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132621⟩, True.intro⟩, step132622⟩, step132623⟩, True.intro⟩, True.intro⟩, step132624⟩, True.intro⟩, step132625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34021 : Forces 13 101 9 [1,0,3,0,0,5,4,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step73100
  decide +kernel

theorem step15075 : Forces 13 101 8 [1,0,3,0,0,5,4,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34021
  decide +kernel

theorem step15076 : Forces 13 101 8 [1,0,3,0,0,5,4,0,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1954941c4a0c3cd1883122082),(1,p 0x1544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6962 : Forces 13 101 7 [1,0,3,0,0,5,4,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step15070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15071⟩, True.intro⟩, step15072⟩, step15073⟩, True.intro⟩, True.intro⟩, step15074⟩, step15075⟩, step15076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2819 : Forces 13 101 6 [1,0,3,0,0,5,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6956⟩, True.intro⟩, step6957⟩, step6958⟩, True.intro⟩, True.intro⟩, step6959⟩, step6960⟩, step6961⟩, step6962⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16048 : Forces 13 101 8 [1,0,5,0,3,0,4,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step16049 : Forces 13 101 8 [1,7,5,0,3,0,4,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16050 : Forces 13 101 8 [1,0,5,7,3,0,4,0,0,0,6,2] [] Required := by
  refine priced 10001 [(57,p 0x32cb25a0e4c8314418820c3162882),(28,p 0x32cb25a0e448314418820c3162882),(455,p 0x32cb24a0e448314418820c3162882),(85,p 0x32cb24a0e44831439881cc3162882),(57,p 0x19659250722418a1cc4162882),(113,p 0x19653250722398a18c4162882),(341,p 0xcb2992838f18c5162882),(114,p 0xcb2992838f18c5122082),(57,p 0xcae990838d18c50e1882)] ?_
  decide +kernel

theorem step16051 : Forces 13 101 8 [1,0,5,0,3,7,4,0,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x32caa4a0e250612828f1c83162882),(714,p 0x32ca64a0e210610828d14830e1882),(715,p 0xcaa990838b10830e1882),(357,p 0x55321080e1882)] ?_
  decide +kernel

theorem step76266 : Forces 13 101 10 [1,0,5,0,3,0,4,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step305921 : Forces 13 101 13 [1,9,5,0,3,0,4,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step305922 : Forces 13 101 13 [1,9,5,12,3,0,4,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step305923 : Forces 13 101 13 [1,9,5,0,3,12,4,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step378739 : Forces 13 101 14 [1,9,5,0,3,0,4,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step378740 : Forces 13 101 14 [1,9,5,13,3,0,4,7,12,0,6,2] [] Required := by
  refine priced 10001 [(278,p 0xc98a48a520528e4483143988),(833,p 0xc98a48a520528e4483143188),(278,p 0x3252924483143188)] ?_
  decide +kernel

theorem step378741 : Forces 13 101 14 [1,9,5,0,3,13,4,7,12,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x314a162106)] ?_
  decide +kernel

theorem step378742 : Forces 13 101 14 [1,9,5,0,3,0,4,7,12,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step305924 : Forces 13 101 13 [1,9,5,0,3,0,4,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step378739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378740⟩, True.intro⟩, step378741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378743 : Forces 13 101 14 [1,9,5,0,3,0,4,7,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378744 : Forces 13 101 14 [1,9,5,13,3,0,4,7,0,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step378745 : Forces 13 101 14 [1,9,5,0,3,13,4,7,0,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step378746 : Forces 13 101 14 [1,9,5,0,3,0,4,7,13,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step305925 : Forces 13 101 13 [1,9,5,0,3,0,4,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step378743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378744⟩, True.intro⟩, step378745⟩, True.intro⟩, True.intro⟩, step378746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213172 : Forces 13 101 12 [1,9,5,0,3,0,4,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step305921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305922⟩, True.intro⟩, step305923⟩, True.intro⟩, True.intro⟩, step305924⟩, step305925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136392 : Forces 13 101 11 [1,9,5,0,3,0,4,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step213172
  decide +kernel

theorem step76267 : Forces 13 101 10 [1,9,5,0,3,0,4,7,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step136392
  decide +kernel

theorem step76268 : Forces 13 101 10 [1,0,5,9,3,0,4,7,0,0,6,2] [] Required := by
  refine priced 10002 [(313,p 0x1964c4a05a4e44831439881cc3162882),(187,p 0x1964a4a04a4e44831439881cc3162882),(313,p 0x1964a4a04a4e448314398818c3162882),(437,p 0xcb2525025271e398a18c4162882)] ?_
  decide +kernel

theorem step76269 : Forces 13 101 10 [1,0,5,0,3,9,4,7,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step76270 : Forces 13 101 10 [1,0,5,0,3,0,4,7,9,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step136393 : Forces 13 101 11 [1,0,5,0,3,0,4,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step136394 : Forces 13 101 11 [1,10,5,0,3,0,4,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step136395 : Forces 13 101 11 [1,0,5,10,3,0,4,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step136396 : Forces 13 101 11 [1,0,5,0,3,10,4,7,0,9,6,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step136397 : Forces 13 101 11 [1,0,5,0,3,0,4,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step76271 : Forces 13 101 10 [1,0,5,0,3,0,4,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step136393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136394⟩, True.intro⟩, step136395⟩, True.intro⟩, step136396⟩, True.intro⟩, True.intro⟩, step136397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35949 : Forces 13 101 9 [1,0,5,0,3,0,4,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step76266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76267⟩, True.intro⟩, step76268⟩, True.intro⟩, step76269⟩, True.intro⟩, True.intro⟩, step76270⟩, step76271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16052 : Forces 13 101 8 [1,0,5,0,3,0,4,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35949
  decide +kernel

theorem step76272 : Forces 13 101 10 [1,0,5,0,3,0,4,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213173 : Forces 13 101 12 [1,9,5,0,3,0,4,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213174 : Forces 13 101 12 [1,9,5,11,3,0,4,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213175 : Forces 13 101 12 [1,9,5,0,3,11,4,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step213176 : Forces 13 101 12 [1,9,5,0,3,0,4,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step213177 : Forces 13 101 12 [1,9,5,0,3,0,4,0,7,11,6,2] [] Required := by
  refine priced 5001 [(278,p 0x2a4a0e44731468a41852082902),(833,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step136398 : Forces 13 101 11 [1,9,5,0,3,0,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step213173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213174⟩, True.intro⟩, step213175⟩, True.intro⟩, step213176⟩, True.intro⟩, step213177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76273 : Forces 13 101 10 [1,9,5,0,3,0,4,0,7,0,6,2] [] Required := by
  refine advance 0 2 ?_ step136398
  decide +kernel

theorem step76274 : Forces 13 101 10 [1,0,5,9,3,0,4,0,7,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0xc98a499250726418a1cc4162882),(417,p 0xc98a49325071e398a18c4162882)] ?_
  decide +kernel

theorem step136399 : Forces 13 101 11 [1,0,5,0,3,9,4,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step136400 : Forces 13 101 11 [1,10,5,0,3,9,4,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 7 16 ?_
  decide +kernel

theorem step136401 : Forces 13 101 11 [1,0,5,10,3,9,4,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step136402 : Forces 13 101 11 [1,0,5,0,3,9,4,10,7,0,6,2] [] Required := by
  refine priced 10000 [(441,p 0x326292314814a38f1c831a3082),(147,p 0x19314914a40d18830e1882),(368,p 0xc98a48d18830e1882),(147,p 0xc98a48d14830e1882),(1471,p 0x294a0a1082)] ?_
  decide +kernel

theorem step136403 : Forces 13 101 11 [1,0,5,0,3,9,4,0,7,10,6,2] [] Required := by
  refine collision 4 7 9 11 16 ?_
  decide +kernel

theorem step76275 : Forces 13 101 10 [1,0,5,0,3,9,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step136399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136400⟩, True.intro⟩, step136401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136402⟩, True.intro⟩, step136403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76276 : Forces 13 101 10 [1,0,5,0,3,0,4,9,7,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76277 : Forces 13 101 10 [1,0,5,0,3,0,4,0,7,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step35950 : Forces 13 101 9 [1,0,5,0,3,0,4,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step76272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76273⟩, True.intro⟩, step76274⟩, True.intro⟩, step76275⟩, True.intro⟩, step76276⟩, True.intro⟩, step76277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16053 : Forces 13 101 8 [1,0,5,0,3,0,4,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35950
  decide +kernel

theorem step76278 : Forces 13 101 10 [1,0,5,0,3,0,4,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76279 : Forces 13 101 10 [1,9,5,0,3,0,4,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step76280 : Forces 13 101 10 [1,0,5,9,3,0,4,0,0,7,6,2] [] Required := by
  refine priced 10000 [(48,p 0xcb25a0e549314418820c31a3082),(104,p 0xcb25a0e54931439881cc31a3082),(48,p 0xcb25a0e54831439881cc31a3082),(19,p 0xcb25a0e44831439881cc3162882),(200,p 0xcb25a0e448314318818c3162882),(200,p 0xcb2520e448314318818c3162882),(19,p 0xcae520e448314318818c3162882),(19,p 0x657210722398a18c4162882),(57,p 0x32b9083911cc5122082),(38,p 0x32a9083911cc5122082),(19,p 0x2aa90839118c5122082),(915,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step76281 : Forces 13 101 10 [1,0,5,0,3,9,4,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step76282 : Forces 13 101 10 [1,0,5,0,3,0,4,9,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step76283 : Forces 13 101 10 [1,0,5,0,3,0,4,0,9,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step35951 : Forces 13 101 9 [1,0,5,0,3,0,4,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step76278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76279⟩, True.intro⟩, step76280⟩, True.intro⟩, step76281⟩, True.intro⟩, step76282⟩, step76283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16054 : Forces 13 101 8 [1,0,5,0,3,0,4,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step35951
  decide +kernel

theorem step7375 : Forces 13 101 7 [1,0,5,0,3,0,4,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step16048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16049⟩, True.intro⟩, step16050⟩, True.intro⟩, step16051⟩, True.intro⟩, step16052⟩, step16053⟩, step16054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2937 : Forces 13 101 6 [1,0,0,5,3,0,4,0,0,0,0,2] [] Required := by
  refine priced 10002 [(105,p 0x1965964b41c99062883106962882),(316,p 0x196595ca41c89062883106962882),(316,p 0x196595ca41c89062883105962882),(316,p 0x1965954941c89062873105962882),(52,p 0x1965544841c78e628731048a1082),(737,p 0x65525290a1082)] ?_
  decide +kernel

theorem step2938 : Forces 13 101 6 [1,0,0,0,3,5,4,0,0,0,0,2] [] Required := by
  refine priced 10008 [(455,p 0x1965964c41c5a0c29052279e3882),(606,p 0x6594d321071638e1882),(1060,p 0x65525291238a1082)] ?_
  decide +kernel

end Pure13L101

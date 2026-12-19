import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30857 : Forces 13 101 9 [1,0,0,0,4,0,0,7,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d320c51e5962882),(1,p 0x3262924d11cc51a4922082),(1,p 0x629444f18c51638e1882)] ?_
  decide +kernel

theorem step120112 : Forces 13 101 11 [1,8,0,0,4,0,0,7,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step191182 : Forces 13 101 12 [1,8,10,0,4,0,0,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step191183 : Forces 13 101 12 [1,8,10,11,4,0,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482689062873103186)] ?_
  decide +kernel

theorem step279156 : Forces 13 101 13 [1,8,10,0,4,11,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279157 : Forces 13 101 13 [1,8,10,12,4,11,0,7,6,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step279158 : Forces 13 101 13 [1,8,10,0,4,11,12,7,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step279159 : Forces 13 101 13 [1,8,10,0,4,11,0,7,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step191184 : Forces 13 101 12 [1,8,10,0,4,11,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step279156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279157⟩, True.intro⟩, True.intro⟩, step279158⟩, True.intro⟩, True.intro⟩, step279159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191185 : Forces 13 101 12 [1,8,10,0,4,0,11,7,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step191186 : Forces 13 101 12 [1,8,10,0,4,0,0,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120113 : Forces 13 101 11 [1,8,10,0,4,0,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step191182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191183⟩, True.intro⟩, step191184⟩, step191185⟩, True.intro⟩, True.intro⟩, step191186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120114 : Forces 13 101 11 [1,8,0,10,4,0,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step191187 : Forces 13 101 12 [1,8,0,0,4,10,0,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step279160 : Forces 13 101 13 [1,8,11,0,4,10,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279161 : Forces 13 101 13 [1,8,11,12,4,10,0,7,6,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step279162 : Forces 13 101 13 [1,8,11,0,4,10,12,7,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step279163 : Forces 13 101 13 [1,8,11,0,4,10,0,7,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191188 : Forces 13 101 12 [1,8,11,0,4,10,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step279160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279161⟩, True.intro⟩, True.intro⟩, step279162⟩, True.intro⟩, True.intro⟩, step279163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191189 : Forces 13 101 12 [1,8,0,11,4,10,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step191190 : Forces 13 101 12 [1,8,0,0,4,10,11,7,6,0,2,3] [] Required := by
  refine priced 21 [(1,p 0x326292314818a38f34518828c2),(1,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step191191 : Forces 13 101 12 [1,8,0,0,4,10,0,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120115 : Forces 13 101 11 [1,8,0,0,4,10,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step191187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191188⟩, step191189⟩, True.intro⟩, True.intro⟩, step191190⟩, True.intro⟩, True.intro⟩, step191191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120116 : Forces 13 101 11 [1,8,0,0,4,0,10,7,6,0,2,3] [] Required := by
  refine priced 10002 [(222,p 0x19314918a40c51c992629134518828c2),(445,p 0x19314918a40c51c992628f34518828c2),(222,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step120117 : Forces 13 101 11 [1,8,0,0,4,0,0,7,6,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step65313 : Forces 13 101 10 [1,8,0,0,4,0,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step120112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120113⟩, step120114⟩, True.intro⟩, step120115⟩, step120116⟩, True.intro⟩, True.intro⟩, step120117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30858 : Forces 13 101 9 [1,8,0,0,4,0,0,7,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65313
  decide +kernel

theorem step30859 : Forces 13 101 9 [1,0,8,0,4,0,0,7,6,0,2,3] [] Required := by
  refine priced 51 [(1,p 0x32629231482e992628f1883162882),(2,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882),(1,p 0x326292314826990628d1883162882),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step30860 : Forces 13 101 9 [1,0,0,8,4,0,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step30861 : Forces 13 101 9 [1,0,0,0,4,8,0,7,6,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x32629231482649cc24e51e6962882),(370,p 0x32629231482641cc20e51a58e1882),(741,p 0x38a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step30862 : Forces 13 101 9 [1,0,0,0,4,0,8,7,6,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30863 : Forces 13 101 9 [1,0,0,0,4,0,0,7,6,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step14093 : Forces 13 101 8 [1,0,0,0,4,0,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step30857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30858⟩, step30859⟩, step30860⟩, True.intro⟩, step30861⟩, step30862⟩, True.intro⟩, True.intro⟩, step30863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14094 : Forces 13 101 8 [1,0,0,0,4,0,0,0,6,7,2,3] [] Required := by
  refine priced 10000 [(102,p 0x194d320c51e7962882),(510,p 0x194d320c51e5962882),(102,p 0x174d11cc51e5962882),(102,p 0x1344f1cc51a58e1882),(919,p 0x1344f18c51638e1882),(102,p 0x113cf18c51638a1082)] ?_
  decide +kernel

theorem step14095 : Forces 13 101 8 [1,0,0,0,4,0,0,0,0,6,2,3] [7] Required := by
  refine priced 18 [(1,p 0x6594d320c51e5962882),(1,p 0x6534d11cc51a4922082),(1,p 0x4d344f18c51638e1882)] ?_
  decide +kernel

theorem step14096 : Forces 13 101 8 [1,7,0,0,4,0,0,0,0,6,2,3] [] Required := by
  refine collision 0 2 9 11 8 ?_
  decide +kernel

theorem step65314 : Forces 13 101 10 [1,0,7,0,4,0,0,0,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step65315 : Forces 13 101 10 [1,9,7,0,4,0,0,0,0,6,2,3] [] Required := by
  refine priced 1 [(1,p 0x4d13c63182108)] ?_
  decide +kernel

theorem step65316 : Forces 13 101 10 [1,0,7,9,4,0,0,0,0,6,2,3] [] Required := by
  refine priced 10000 [(48,p 0x19657549314418820c31a3082),(104,p 0x1965754931439881cc31a3082),(48,p 0x1965754831439881cc31a3082),(19,p 0x1965744831439881cc3162882),(200,p 0x19657448314318818c3162882),(200,p 0x19655448314318818c3162882),(19,p 0x195d5448314318818c3162882),(19,p 0xcae8a2398a18c4162882),(57,p 0x6574511cc5122082),(38,p 0x6554511cc5122082),(19,p 0x55545118c5122082),(915,p 0x55144f18c50e1882)] ?_
  decide +kernel

theorem step65317 : Forces 13 101 10 [1,0,7,0,4,9,0,0,0,6,2,3] [] Required := by
  refine priced 10 [(2,p 0x194d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step65318 : Forces 13 101 10 [1,0,7,0,4,0,9,0,0,6,2,3] [] Required := by
  refine priced 4 [(1,p 0x174c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step120118 : Forces 13 101 11 [1,0,7,0,4,0,0,9,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step120119 : Forces 13 101 11 [1,10,7,0,4,0,0,9,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step120120 : Forces 13 101 11 [1,0,7,10,4,0,0,9,0,6,2,3] [] Required := by
  refine priced 10000 [(978,p 0xc989413448314398818c3162882),(109,p 0xc9894113c6314318818c3162882),(326,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step120121 : Forces 13 101 11 [1,0,7,0,4,10,0,9,0,6,2,3] [] Required := by
  refine priced 10003 [(385,p 0xc98941320e610728f1883162882),(769,p 0xc94941120e60e728d14830e1882),(1923,p 0x94a439ce10840a1082),(1154,p 0x39ce)] ?_
  decide +kernel

theorem step279164 : Forces 13 101 13 [1,0,7,0,4,0,10,9,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step279165 : Forces 13 101 13 [1,12,7,0,4,0,10,9,0,6,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step279166 : Forces 13 101 13 [1,0,7,12,4,0,10,9,0,6,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step363133 : Forces 13 101 14 [1,0,7,0,4,12,10,9,0,6,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step435400 : Forces 13 101 16 [1,13,7,0,4,12,10,9,0,6,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step435401 : Forces 13 101 16 [1,13,7,15,4,12,10,9,0,6,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step435402 : Forces 13 101 16 [1,13,7,0,4,12,10,9,15,6,2,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step411168 : Forces 13 101 15 [1,13,7,0,4,12,10,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step435400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363134 : Forces 13 101 14 [1,13,7,0,4,12,10,9,0,6,2,3] [] Required := by
  refine advance 0 2 ?_ step411168
  decide +kernel

theorem step363135 : Forces 13 101 14 [1,0,7,13,4,12,10,9,0,6,2,3] [] Required := by
  refine priced 9 [(1,p 0x3262502527162882)] ?_
  decide +kernel

theorem step363136 : Forces 13 101 14 [1,0,7,0,4,12,10,9,13,6,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step279167 : Forces 13 101 13 [1,0,7,0,4,12,10,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step363133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step363134⟩, True.intro⟩, step363135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279168 : Forces 13 101 13 [1,0,7,0,4,0,10,9,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step191192 : Forces 13 101 12 [1,0,7,0,4,0,10,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step279164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step279165⟩, True.intro⟩, step279166⟩, True.intro⟩, step279167⟩, True.intro⟩, True.intro⟩, step279168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120122 : Forces 13 101 11 [1,0,7,0,4,0,10,9,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step191192
  decide +kernel

theorem step120123 : Forces 13 101 11 [1,0,7,0,4,0,0,9,10,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step65319 : Forces 13 101 10 [1,0,7,0,4,0,0,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step120118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120119⟩, True.intro⟩, step120120⟩, True.intro⟩, step120121⟩, step120122⟩, True.intro⟩, step120123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65320 : Forces 13 101 10 [1,0,7,0,4,0,0,0,9,6,2,3] [] Required := by
  refine priced 8 [(1,p 0x9a278e628d14830e1882),(1,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step30864 : Forces 13 101 9 [1,0,7,0,4,0,0,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step65314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65315⟩, True.intro⟩, step65316⟩, True.intro⟩, step65317⟩, step65318⟩, step65319⟩, step65320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14097 : Forces 13 101 8 [1,0,7,0,4,0,0,0,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step30864
  decide +kernel

theorem step14098 : Forces 13 101 8 [1,0,0,7,4,0,0,0,0,6,2,3] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step14099 : Forces 13 101 8 [1,0,0,0,4,7,0,0,0,6,2,3] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step65321 : Forces 13 101 10 [1,0,0,0,4,0,7,0,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step65322 : Forces 13 101 10 [1,9,0,0,4,0,7,0,0,6,2,3] [] Required := by
  refine priced 10001 [(417,p 0x194c841c78e628b2c318818c2),(1250,p 0x194c841c78e628b1c318818c2),(833,p 0x26890838f18c51618c6),(833,p 0x26421018c61618c6),(2500,p 0x21081218c6)] ?_
  decide +kernel

theorem step120124 : Forces 13 101 11 [1,0,9,0,4,0,7,0,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step120125 : Forces 13 101 11 [1,10,9,0,4,0,7,0,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step120126 : Forces 13 101 11 [1,0,9,10,4,0,7,0,0,6,2,3] [] Required := by
  refine priced 10002 [(182,p 0xcb2620e44831439881cc3162882),(409,p 0xcb2520e44831439881cc3162882),(182,p 0xcb2520e448314398818c3162882),(272,p 0x32990838f18c5122082),(546,p 0x26890838f18c50e1882)] ?_
  decide +kernel

theorem step120127 : Forces 13 101 11 [1,0,9,0,4,10,7,0,0,6,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x653210710830d14830e1882),(208,p 0x653210710830910830e1882),(625,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step279169 : Forces 13 101 13 [1,0,9,0,4,0,7,10,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step411169 : Forces 13 101 15 [1,12,9,0,4,0,7,10,0,6,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step435403 : Forces 13 101 16 [1,12,9,14,4,0,7,10,0,6,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435404 : Forces 13 101 16 [1,12,9,14,4,15,7,10,0,6,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step435405 : Forces 13 101 16 [1,12,9,14,4,0,7,10,15,6,2,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step411170 : Forces 13 101 15 [1,12,9,14,4,0,7,10,0,6,2,3] [] Required := by
  refine splitGap ?_ step435403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435404⟩, True.intro⟩, True.intro⟩, step435405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411171 : Forces 13 101 15 [1,12,9,0,4,14,7,10,0,6,2,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step411172 : Forces 13 101 15 [1,12,9,0,4,0,7,10,14,6,2,3] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step363137 : Forces 13 101 14 [1,12,9,0,4,0,7,10,0,6,2,3] [] Required := by
  refine splitGap ?_ step411169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411170⟩, True.intro⟩, step411171⟩, True.intro⟩, True.intro⟩, step411172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279170 : Forces 13 101 13 [1,12,9,0,4,0,7,10,0,6,2,3] [] Required := by
  refine advance 0 2 ?_ step363137
  decide +kernel

theorem step279171 : Forces 13 101 13 [1,0,9,12,4,0,7,10,0,6,2,3] [] Required := by
  refine priced 9999 [(769,p 0x64c4a05a4e448314398818c3162882),(1539,p 0x12948d18c50a1082)] ?_
  decide +kernel

theorem step279172 : Forces 13 101 13 [1,0,9,0,4,12,7,10,0,6,2,3] [] Required := by
  refine priced 10001 [(1667,p 0xc92940b14830e1882),(1666,p 0x4a5214840a1082)] ?_
  decide +kernel

theorem step279173 : Forces 13 101 13 [1,0,9,0,4,0,7,10,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step191193 : Forces 13 101 12 [1,0,9,0,4,0,7,10,0,6,2,3] [] Required := by
  refine splitGap ?_ step279169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step279170⟩, True.intro⟩, step279171⟩, True.intro⟩, step279172⟩, True.intro⟩, True.intro⟩, step279173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120128 : Forces 13 101 11 [1,0,9,0,4,0,7,10,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step191193
  decide +kernel

theorem step120129 : Forces 13 101 11 [1,0,9,0,4,0,7,0,10,6,2,3] [] Required := by
  refine priced 10001 [(588,p 0x54941c78e628d14830e1882),(1177,p 0x54941c78e628b14830e1882),(588,p 0x44841c78e628b14830e1882)] ?_
  decide +kernel

theorem step65323 : Forces 13 101 10 [1,0,9,0,4,0,7,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step120124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120125⟩, True.intro⟩, step120126⟩, True.intro⟩, step120127⟩, True.intro⟩, step120128⟩, step120129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65324 : Forces 13 101 10 [1,0,0,9,4,0,7,0,0,6,2,3] [] Required := by
  refine priced 10002 [(741,p 0x1964b41c89062873106962882),(370,p 0x194c841c78e628631058e1882),(370,p 0x42103c631438a1082),(371,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step65325 : Forces 13 101 10 [1,0,0,0,4,9,7,0,0,6,2,3] [] Required := by
  refine priced 10006 [(233,p 0x1964c41c620c2d052279a3082),(581,p 0x65321071638e1882),(2674,p 0x1321081638a1082)] ?_
  decide +kernel

theorem step120130 : Forces 13 101 11 [1,0,0,0,4,0,7,9,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step120131 : Forces 13 101 11 [1,10,0,0,4,0,7,9,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step279174 : Forces 13 101 13 [1,0,10,0,4,0,7,9,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step411173 : Forces 13 101 15 [1,12,10,0,4,0,7,9,0,6,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step411174 : Forces 13 101 15 [1,12,10,14,4,0,7,9,0,6,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98940c49c89062873103186)] ?_
  decide +kernel

theorem step435406 : Forces 13 101 16 [1,12,10,0,4,14,7,9,0,6,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step435407 : Forces 13 101 16 [1,12,10,15,4,14,7,9,0,6,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step435408 : Forces 13 101 16 [1,12,10,0,4,14,7,9,15,6,2,3] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step411175 : Forces 13 101 15 [1,12,10,0,4,14,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step435406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411176 : Forces 13 101 15 [1,12,10,0,4,0,7,9,14,6,2,3] [] Required := by
  refine collision 1 3 8 11 22 ?_
  decide +kernel

theorem step363138 : Forces 13 101 14 [1,12,10,0,4,0,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step411173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411174⟩, True.intro⟩, step411175⟩, True.intro⟩, True.intro⟩, step411176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279175 : Forces 13 101 13 [1,12,10,0,4,0,7,9,0,6,2,3] [] Required := by
  refine advance 0 2 ?_ step363138
  decide +kernel

theorem step279176 : Forces 13 101 13 [1,0,10,12,4,0,7,9,0,6,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step279177 : Forces 13 101 13 [1,0,10,0,4,12,7,9,0,6,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step279178 : Forces 13 101 13 [1,0,10,0,4,0,7,9,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step191194 : Forces 13 101 12 [1,0,10,0,4,0,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step279174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step279175⟩, True.intro⟩, step279176⟩, True.intro⟩, step279177⟩, True.intro⟩, True.intro⟩, step279178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120132 : Forces 13 101 11 [1,0,10,0,4,0,7,9,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step191194
  decide +kernel

theorem step120133 : Forces 13 101 11 [1,0,0,10,4,0,7,9,0,6,2,3] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c99062883106962882),(1333,p 0x4a5234631438a1082)] ?_
  decide +kernel

theorem step120134 : Forces 13 101 11 [1,0,0,0,4,10,7,9,0,6,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x1925281a48e1882),(1666,p 0x25291638a1082)] ?_
  decide +kernel

theorem step120135 : Forces 13 101 11 [1,0,0,0,4,0,7,9,10,6,2,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step65326 : Forces 13 101 10 [1,0,0,0,4,0,7,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step120130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120131⟩, step120132⟩, step120133⟩, True.intro⟩, step120134⟩, True.intro⟩, True.intro⟩, step120135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65327 : Forces 13 101 10 [1,0,0,0,4,0,7,0,9,6,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc98839320c51e7962882),(357,p 0x990838f1cc51a58e1882),(1429,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step30865 : Forces 13 101 9 [1,0,0,0,4,0,7,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step65321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65322⟩, step65323⟩, step65324⟩, True.intro⟩, step65325⟩, True.intro⟩, step65326⟩, step65327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14100 : Forces 13 101 8 [1,0,0,0,4,0,7,0,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step30865
  decide +kernel

theorem step65328 : Forces 13 101 10 [1,0,0,0,4,0,0,7,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step65329 : Forces 13 101 10 [1,9,0,0,4,0,0,7,0,6,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1931282e890628d2c518828c2),(2666,p 0x4a523cd18c51218c6),(1334,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step120136 : Forces 13 101 11 [1,0,9,0,4,0,0,7,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step120137 : Forces 13 101 11 [1,10,9,0,4,0,0,7,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step120138 : Forces 13 101 11 [1,0,9,10,4,0,0,7,0,6,2,3] [] Required := by
  refine priced 10000 [(978,p 0xc989413448314398818c3162882),(109,p 0xc9894113c6314318818c3162882),(326,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step120139 : Forces 13 101 11 [1,0,9,0,4,10,0,7,0,6,2,3] [] Required := by
  refine priced 10003 [(385,p 0xc98941320e610728f1883162882),(769,p 0xc94941120e60e728d14830e1882),(1923,p 0x94a439ce10840a1082),(1154,p 0x39ce)] ?_
  decide +kernel

theorem step279179 : Forces 13 101 13 [1,0,9,0,4,0,10,7,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step279180 : Forces 13 101 13 [1,12,9,0,4,0,10,7,0,6,2,3] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0624e44831478c41852082902),(834,p 0x63182108),(1666,p 0x318c)] ?_
  decide +kernel

theorem step279181 : Forces 13 101 13 [1,0,9,12,4,0,10,7,0,6,2,3] [] Required := by
  refine priced 9999 [(769,p 0x64c4a05a4e448314398818c3162882),(1539,p 0x12948d18c50a1082)] ?_
  decide +kernel

theorem step363139 : Forces 13 101 14 [1,0,9,0,4,12,10,7,0,6,2,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step363140 : Forces 13 101 14 [1,13,9,0,4,12,10,7,0,6,2,3] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step363141 : Forces 13 101 14 [1,0,9,13,4,12,10,7,0,6,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step363142 : Forces 13 101 14 [1,0,9,0,4,12,10,7,13,6,2,3] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step279182 : Forces 13 101 13 [1,0,9,0,4,12,10,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step363139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step363140⟩, True.intro⟩, step363141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279183 : Forces 13 101 13 [1,0,9,0,4,0,10,7,12,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step191195 : Forces 13 101 12 [1,0,9,0,4,0,10,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step279179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step279180⟩, True.intro⟩, step279181⟩, True.intro⟩, step279182⟩, True.intro⟩, True.intro⟩, step279183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120140 : Forces 13 101 11 [1,0,9,0,4,0,10,7,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step191195
  decide +kernel

theorem step120141 : Forces 13 101 11 [1,0,9,0,4,0,0,7,10,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step65330 : Forces 13 101 10 [1,0,9,0,4,0,0,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step120136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120137⟩, True.intro⟩, step120138⟩, True.intro⟩, step120139⟩, step120140⟩, True.intro⟩, step120141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65331 : Forces 13 101 10 [1,0,0,9,4,0,0,7,0,6,2,3] [] Required := by
  refine priced 10000 [(682,p 0x1931283289062873106962882),(227,p 0x1931282289062873106962882),(909,p 0xf34631438a1082)] ?_
  decide +kernel

theorem step65332 : Forces 13 101 10 [1,0,0,0,4,9,0,7,0,6,2,3] [] Required := by
  refine priced 10003 [(385,p 0x1931282641cc20e51e6962882),(577,p 0x1931282641cc20e51a58e1882),(192,p 0x192d282241cc1ce51a58e1882),(1923,p 0x1ce71238a1082)] ?_
  decide +kernel

theorem step65333 : Forces 13 101 10 [1,0,0,0,4,0,9,7,0,6,2,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939120c51e6962882),(1429,p 0x12948d18c51238a1082),(714,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step65334 : Forces 13 101 10 [1,0,0,0,4,0,0,7,9,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step30866 : Forces 13 101 9 [1,0,0,0,4,0,0,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step65328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65329⟩, step65330⟩, step65331⟩, True.intro⟩, step65332⟩, step65333⟩, True.intro⟩, step65334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14101 : Forces 13 101 8 [1,0,0,0,4,0,0,7,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step30866
  decide +kernel

theorem step14102 : Forces 13 101 8 [1,0,0,0,4,0,0,0,7,6,2,3] [] Required := by
  refine priced 10000 [(102,p 0x194d320c51e7962882),(510,p 0x194d320c51e5962882),(102,p 0x174d11cc51e5962882),(102,p 0x1344f1cc51a58e1882),(919,p 0x1344f18c51638e1882),(102,p 0x113cf18c51638a1082)] ?_
  decide +kernel

theorem step6731 : Forces 13 101 7 [1,0,0,0,4,0,0,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step14095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14096⟩, step14097⟩, step14098⟩, True.intro⟩, step14099⟩, step14100⟩, step14101⟩, step14102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6732 : Forces 13 101 7 [1,0,0,0,0,4,0,0,0,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step30867 : Forces 13 101 9 [1,6,0,0,0,4,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101

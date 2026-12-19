import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7515 : Forces 13 101 7 [1,0,0,0,3,0,0,0,0,4,5,2] [6] Required := by
  refine priced 18 [(1,p 0x6594d320c51e5962882),(1,p 0x6534d11cc51a4922082),(1,p 0x4d344f18c51638e1882)] ?_
  decide +kernel

theorem step7516 : Forces 13 101 7 [1,6,0,0,3,0,0,0,0,4,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step36438 : Forces 13 101 9 [1,0,6,0,3,0,0,0,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step36439 : Forces 13 101 9 [1,8,6,0,3,0,0,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step36440 : Forces 13 101 9 [1,0,6,8,3,0,0,0,0,4,5,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step36441 : Forces 13 101 9 [1,0,6,0,3,8,0,0,0,4,5,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step36442 : Forces 13 101 9 [1,0,6,0,3,0,8,0,0,4,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c78e628b14830e1882),(833,p 0x1544841c78e628b14830e1882),(3333,p 0x4210)] ?_
  decide +kernel

theorem step137081 : Forces 13 101 11 [1,0,6,0,3,0,0,8,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step137082 : Forces 13 101 11 [1,10,6,0,3,0,0,8,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step137083 : Forces 13 101 11 [1,0,6,10,3,0,0,8,0,4,5,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step137084 : Forces 13 101 11 [1,0,6,0,3,10,0,8,0,4,5,2] [] Required := by
  refine priced 10000 [(667,p 0xc98941320e610728d1883162882),(666,p 0xc94941120e60e728d14830e1882),(1000,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step306288 : Forces 13 101 13 [1,0,6,0,3,0,10,8,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step306289 : Forces 13 101 13 [1,12,6,0,3,0,10,8,0,4,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step306290 : Forces 13 101 13 [1,0,6,12,3,0,10,8,0,4,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step379021 : Forces 13 101 14 [1,0,6,0,3,12,10,8,0,4,5,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step446952 : Forces 13 101 17 [1,13,6,0,3,12,10,8,0,4,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446953 : Forces 13 101 17 [1,13,6,16,3,12,10,8,0,4,5,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step446954 : Forces 13 101 17 [1,13,6,0,3,12,10,8,16,4,5,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step439027 : Forces 13 101 16 [1,13,6,0,3,12,10,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step446952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419437 : Forces 13 101 15 [1,13,6,0,3,12,10,8,0,4,5,2] [] Required := by
  refine advance 4 6 ?_ step439027
  decide +kernel

theorem step379022 : Forces 13 101 14 [1,13,6,0,3,12,10,8,0,4,5,2] [] Required := by
  refine advance 0 2 ?_ step419437
  decide +kernel

theorem step379023 : Forces 13 101 14 [1,0,6,13,3,12,10,8,0,4,5,2] [] Required := by
  refine collision 2 5 5 7 22 ?_
  decide +kernel

theorem step379024 : Forces 13 101 14 [1,0,6,0,3,12,10,8,13,4,5,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step306291 : Forces 13 101 13 [1,0,6,0,3,12,10,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step379021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step379022⟩, True.intro⟩, step379023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306292 : Forces 13 101 13 [1,0,6,0,3,0,10,8,12,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step213687 : Forces 13 101 12 [1,0,6,0,3,0,10,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step306288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step306289⟩, True.intro⟩, step306290⟩, True.intro⟩, step306291⟩, True.intro⟩, True.intro⟩, step306292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137085 : Forces 13 101 11 [1,0,6,0,3,0,10,8,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step213687
  decide +kernel

theorem step137086 : Forces 13 101 11 [1,0,6,0,3,0,0,8,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step77031 : Forces 13 101 10 [1,0,6,0,3,0,0,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step137081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137082⟩, True.intro⟩, step137083⟩, True.intro⟩, step137084⟩, step137085⟩, True.intro⟩, step137086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36443 : Forces 13 101 9 [1,0,6,0,3,0,0,8,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step77031
  decide +kernel

theorem step36444 : Forces 13 101 9 [1,0,6,0,3,0,0,0,8,4,5,2] [] Required := by
  refine priced 8 [(1,p 0xaa678e628b14830e1882),(1,p 0x9a278c628b14830e1882)] ?_
  decide +kernel

theorem step16361 : Forces 13 101 8 [1,0,6,0,3,0,0,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step36438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36439⟩, True.intro⟩, step36440⟩, True.intro⟩, step36441⟩, step36442⟩, step36443⟩, step36444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7517 : Forces 13 101 7 [1,0,6,0,3,0,0,0,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step16361
  decide +kernel

theorem step7518 : Forces 13 101 7 [1,0,0,6,3,0,0,0,0,4,5,2] [] Required := by
  refine collision 3 5 9 11 9 ?_
  decide +kernel

theorem step7519 : Forces 13 101 7 [1,0,0,0,3,6,0,0,0,4,5,2] [] Required := by
  refine collision 4 6 9 11 9 ?_
  decide +kernel

theorem step36445 : Forces 13 101 9 [1,0,0,0,3,0,6,0,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step36446 : Forces 13 101 9 [1,8,0,0,3,0,6,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step137087 : Forces 13 101 11 [1,0,8,0,3,0,6,0,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step137088 : Forces 13 101 11 [1,10,8,0,3,0,6,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step137089 : Forces 13 101 11 [1,0,8,10,3,0,6,0,0,4,5,2] [] Required := by
  refine priced 9998 [(833,p 0xcb2520e448314398818c3162882),(500,p 0x55121071e398a18c40e1882),(667,p 0x1321080a1082)] ?_
  decide +kernel

theorem step137090 : Forces 13 101 11 [1,0,8,0,3,10,6,0,0,4,5,2] [] Required := by
  refine priced 16 [(2,p 0xca6420e210610828d14830e1882),(1,p 0x32890838b10830e1882),(1,p 0x2a890838b10830e1882),(2,p 0x4210)] ?_
  decide +kernel

theorem step306293 : Forces 13 101 13 [1,0,8,0,3,0,6,10,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419438 : Forces 13 101 15 [1,12,8,0,3,0,6,10,0,4,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419439 : Forces 13 101 15 [1,12,8,14,3,0,6,10,0,4,5,2] [] Required := by
  refine priced 13 [(1,p 0xc98940b49c89062873103186),(1,p 0x29291e398a)] ?_
  decide +kernel

theorem step419440 : Forces 13 101 15 [1,12,8,0,3,14,6,10,0,4,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step419441 : Forces 13 101 15 [1,12,8,0,3,0,6,10,14,4,5,2] [] Required := by
  refine priced 10002 [(667,p 0x44831468a41852082902),(1333,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step379025 : Forces 13 101 14 [1,12,8,0,3,0,6,10,0,4,5,2] [] Required := by
  refine splitGap ?_ step419438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419439⟩, True.intro⟩, step419440⟩, True.intro⟩, True.intro⟩, step419441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306294 : Forces 13 101 13 [1,12,8,0,3,0,6,10,0,4,5,2] [] Required := by
  refine advance 0 2 ?_ step379025
  decide +kernel

theorem step306295 : Forces 13 101 13 [1,0,8,12,3,0,6,10,0,4,5,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a05a4e448314398818c3162882),(1364,p 0x18c60a1082)] ?_
  decide +kernel

theorem step306296 : Forces 13 101 13 [1,0,8,0,3,12,6,10,0,4,5,2] [] Required := by
  refine priced 40 [(1,p 0x19312814938d14830e1882),(4,p 0xc92940d14830e1882),(5,p 0x14948b10830e1882)] ?_
  decide +kernel

theorem step306297 : Forces 13 101 13 [1,0,8,0,3,0,6,10,12,4,5,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step213688 : Forces 13 101 12 [1,0,8,0,3,0,6,10,0,4,5,2] [] Required := by
  refine splitGap ?_ step306293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step306294⟩, True.intro⟩, step306295⟩, True.intro⟩, step306296⟩, True.intro⟩, True.intro⟩, step306297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137091 : Forces 13 101 11 [1,0,8,0,3,0,6,10,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step213688
  decide +kernel

theorem step137092 : Forces 13 101 11 [1,0,8,0,3,0,6,0,10,4,5,2] [] Required := by
  refine priced 16 [(1,p 0x64a41c890628f1c83162882),(2,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step77032 : Forces 13 101 10 [1,0,8,0,3,0,6,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step137087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137088⟩, True.intro⟩, step137089⟩, True.intro⟩, step137090⟩, True.intro⟩, step137091⟩, step137092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36447 : Forces 13 101 9 [1,0,8,0,3,0,6,0,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step77032
  decide +kernel

theorem step36448 : Forces 13 101 9 [1,0,0,8,3,0,6,0,0,4,5,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step36449 : Forces 13 101 9 [1,0,0,0,3,8,6,0,0,4,5,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step36450 : Forces 13 101 9 [1,0,0,0,3,0,6,8,0,4,5,2] [] Required := by
  refine priced 9998 [(526,p 0x19312818939320c5226962882),(263,p 0x19312818939120c51e6962882),(790,p 0x18c61238a1082),(1053,p 0x631838a1082)] ?_
  decide +kernel

theorem step36451 : Forces 13 101 9 [1,0,0,0,3,0,6,0,8,4,5,2] [] Required := by
  refine priced 10000 [(192,p 0xc98839320c51e5962882),(770,p 0xa92838f1cc51e58e1882),(256,p 0x990838f18c51658e1882),(961,p 0x990838f18c51638e1882),(257,p 0x1638a1082)] ?_
  decide +kernel

theorem step16362 : Forces 13 101 8 [1,0,0,0,3,0,6,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step36445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36446⟩, step36447⟩, step36448⟩, True.intro⟩, step36449⟩, True.intro⟩, step36450⟩, step36451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7520 : Forces 13 101 7 [1,0,0,0,3,0,6,0,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step16362
  decide +kernel

theorem step36452 : Forces 13 101 9 [1,0,0,0,3,0,0,6,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step36453 : Forces 13 101 9 [1,8,0,0,3,0,0,6,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step137093 : Forces 13 101 11 [1,0,8,0,3,0,0,6,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step137094 : Forces 13 101 11 [1,10,8,0,3,0,0,6,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step137095 : Forces 13 101 11 [1,0,8,10,3,0,0,6,0,4,5,2] [] Required := by
  refine priced 9998 [(294,p 0xc98941544831441881cc3162882),(882,p 0xc989411447314318818c3162882),(295,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step137096 : Forces 13 101 11 [1,0,8,0,3,10,0,6,0,4,5,2] [] Required := by
  refine priced 10003 [(385,p 0xc98941520e610728f1883162882),(769,p 0xc98941120e610728d14830e1882),(1923,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step306298 : Forces 13 101 13 [1,0,8,0,3,0,10,6,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step419442 : Forces 13 101 15 [1,12,8,0,3,0,10,6,0,4,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419443 : Forces 13 101 15 [1,12,8,14,3,0,10,6,0,4,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98940b49c89062873103186)] ?_
  decide +kernel

theorem step439028 : Forces 13 101 16 [1,12,8,0,3,14,10,6,0,4,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step439029 : Forces 13 101 16 [1,12,8,15,3,14,10,6,0,4,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e)] ?_
  decide +kernel

theorem step439030 : Forces 13 101 16 [1,12,8,0,3,14,10,6,15,4,5,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step419444 : Forces 13 101 15 [1,12,8,0,3,14,10,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step439028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419445 : Forces 13 101 15 [1,12,8,0,3,0,10,6,14,4,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step379026 : Forces 13 101 14 [1,12,8,0,3,0,10,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step419442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419443⟩, True.intro⟩, step419444⟩, True.intro⟩, True.intro⟩, step419445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306299 : Forces 13 101 13 [1,12,8,0,3,0,10,6,0,4,5,2] [] Required := by
  refine advance 0 2 ?_ step379026
  decide +kernel

theorem step306300 : Forces 13 101 13 [1,0,8,12,3,0,10,6,0,4,5,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a05a4e448314398818c3162882),(1364,p 0x18c60a1082)] ?_
  decide +kernel

theorem step379027 : Forces 13 101 14 [1,0,8,0,3,12,10,6,0,4,5,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step379028 : Forces 13 101 14 [1,13,8,0,3,12,10,6,0,4,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step379029 : Forces 13 101 14 [1,0,8,13,3,12,10,6,0,4,5,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step379030 : Forces 13 101 14 [1,0,8,0,3,12,10,6,13,4,5,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step306301 : Forces 13 101 13 [1,0,8,0,3,12,10,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step379027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step379028⟩, True.intro⟩, step379029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306302 : Forces 13 101 13 [1,0,8,0,3,0,10,6,12,4,5,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step213689 : Forces 13 101 12 [1,0,8,0,3,0,10,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step306298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step306299⟩, True.intro⟩, step306300⟩, True.intro⟩, step306301⟩, True.intro⟩, True.intro⟩, step306302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137097 : Forces 13 101 11 [1,0,8,0,3,0,10,6,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step213689
  decide +kernel

theorem step137098 : Forces 13 101 11 [1,0,8,0,3,0,0,6,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step77033 : Forces 13 101 10 [1,0,8,0,3,0,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step137093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137094⟩, True.intro⟩, step137095⟩, True.intro⟩, step137096⟩, step137097⟩, True.intro⟩, step137098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36454 : Forces 13 101 9 [1,0,8,0,3,0,0,6,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step77033
  decide +kernel

theorem step36455 : Forces 13 101 9 [1,0,0,8,3,0,0,6,0,4,5,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step36456 : Forces 13 101 9 [1,0,0,0,3,8,0,6,0,4,5,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step36457 : Forces 13 101 9 [1,0,0,0,3,0,8,6,0,4,5,2] [] Required := by
  refine priced 9998 [(526,p 0x19312818939320c5226962882),(263,p 0x19312818939120c51e6962882),(790,p 0x18c61238a1082),(1053,p 0x631838a1082)] ?_
  decide +kernel

theorem step36458 : Forces 13 101 9 [1,0,0,0,3,0,0,6,8,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step16363 : Forces 13 101 8 [1,0,0,0,3,0,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step36452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36453⟩, step36454⟩, step36455⟩, True.intro⟩, step36456⟩, step36457⟩, True.intro⟩, step36458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7521 : Forces 13 101 7 [1,0,0,0,3,0,0,6,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step16363
  decide +kernel

theorem step7522 : Forces 13 101 7 [1,0,0,0,3,0,0,0,6,4,5,2] [] Required := by
  refine priced 20 [(1,p 0x1955320c51e7962882),(3,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step2969 : Forces 13 101 6 [1,0,0,0,3,0,0,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step7515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7516⟩, step7517⟩, step7518⟩, True.intro⟩, step7519⟩, step7520⟩, step7521⟩, step7522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2970 : Forces 13 101 6 [1,0,0,0,3,0,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594d320c51e5962882),(1,p 0x196534d11cc51a4922082),(1,p 0x194d344f18c51638e1882)] ?_
  decide +kernel

theorem step2971 : Forces 13 101 6 [1,5,0,0,3,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step16364 : Forces 13 101 8 [1,0,5,0,3,0,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step77034 : Forces 13 101 10 [1,7,5,0,3,0,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step77035 : Forces 13 101 10 [1,7,5,9,3,0,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step77036 : Forces 13 101 10 [1,7,5,0,3,9,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step137099 : Forces 13 101 11 [1,7,5,0,3,0,9,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step137100 : Forces 13 101 11 [1,7,5,10,3,0,9,0,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step137101 : Forces 13 101 11 [1,7,5,0,3,10,9,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step213690 : Forces 13 101 12 [1,7,5,0,3,0,9,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213691 : Forces 13 101 12 [1,7,5,11,3,0,9,10,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 19 ?_
  decide +kernel

theorem step213692 : Forces 13 101 12 [1,7,5,0,3,11,9,10,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52),(1,p 0x4a52)] ?_
  decide +kernel

theorem step419446 : Forces 13 101 15 [1,7,5,0,3,0,9,10,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419447 : Forces 13 101 15 [1,7,5,14,3,0,9,10,11,0,4,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step439031 : Forces 13 101 16 [1,7,5,0,3,14,9,10,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439032 : Forces 13 101 16 [1,7,5,15,3,14,9,10,11,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step439033 : Forces 13 101 16 [1,7,5,0,3,14,9,10,11,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step419448 : Forces 13 101 15 [1,7,5,0,3,14,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step439031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439034 : Forces 13 101 16 [1,7,5,0,3,0,9,10,11,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439035 : Forces 13 101 16 [1,7,5,15,3,0,9,10,11,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step439036 : Forces 13 101 16 [1,7,5,0,3,15,9,10,11,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step419449 : Forces 13 101 15 [1,7,5,0,3,0,9,10,11,14,4,2] [] Required := by
  refine splitGap ?_ step439034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439035⟩, True.intro⟩, step439036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379031 : Forces 13 101 14 [1,7,5,0,3,0,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step419446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419447⟩, True.intro⟩, step419448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306303 : Forces 13 101 13 [1,7,5,0,3,0,9,10,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step379031
  decide +kernel

theorem step213693 : Forces 13 101 12 [1,7,5,0,3,0,9,10,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step306303
  decide +kernel

theorem step213694 : Forces 13 101 12 [1,7,5,0,3,0,9,10,0,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x4a523463142908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step137102 : Forces 13 101 11 [1,7,5,0,3,0,9,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step213690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213691⟩, True.intro⟩, step213692⟩, True.intro⟩, True.intro⟩, step213693⟩, step213694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213695 : Forces 13 101 12 [1,7,5,0,3,0,9,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213696 : Forces 13 101 12 [1,7,5,11,3,0,9,0,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step213697 : Forces 13 101 12 [1,7,5,0,3,11,9,0,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250710830841468c41852082902),(4,p 0xa5284210)] ?_
  decide +kernel

theorem step419450 : Forces 13 101 15 [1,7,5,0,3,0,9,11,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419451 : Forces 13 101 15 [1,7,5,14,3,0,9,11,10,0,4,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step439037 : Forces 13 101 16 [1,7,5,0,3,14,9,11,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439038 : Forces 13 101 16 [1,7,5,15,3,14,9,11,10,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step439039 : Forces 13 101 16 [1,7,5,0,3,14,9,11,10,15,4,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step419452 : Forces 13 101 15 [1,7,5,0,3,14,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step439037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419453 : Forces 13 101 15 [1,7,5,0,3,0,9,11,10,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step379032 : Forces 13 101 14 [1,7,5,0,3,0,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step419450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419451⟩, True.intro⟩, step419452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306304 : Forces 13 101 13 [1,7,5,0,3,0,9,11,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step379032
  decide +kernel

theorem step213698 : Forces 13 101 12 [1,7,5,0,3,0,9,11,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step306304
  decide +kernel

theorem step213699 : Forces 13 101 12 [1,7,5,0,3,0,9,0,10,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906),(1,p 0x4210)] ?_
  decide +kernel

theorem step137103 : Forces 13 101 11 [1,7,5,0,3,0,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step213695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213696⟩, True.intro⟩, step213697⟩, True.intro⟩, step213698⟩, True.intro⟩, step213699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137104 : Forces 13 101 11 [1,7,5,0,3,0,9,0,0,10,4,2] [] Required := by
  refine priced 2 [(1,p 0x2642103463142908),(1,p 0x264210)] ?_
  decide +kernel

theorem step77037 : Forces 13 101 10 [1,7,5,0,3,0,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step137099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137100⟩, True.intro⟩, step137101⟩, True.intro⟩, step137102⟩, step137103⟩, step137104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137105 : Forces 13 101 11 [1,7,5,0,3,0,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step137106 : Forces 13 101 11 [1,7,5,10,3,0,0,9,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step137107 : Forces 13 101 11 [1,7,5,0,3,10,0,9,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step213700 : Forces 13 101 12 [1,7,5,0,3,0,10,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213701 : Forces 13 101 12 [1,7,5,11,3,0,10,9,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 19 ?_
  decide +kernel

theorem step213702 : Forces 13 101 12 [1,7,5,0,3,11,10,9,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52),(1,p 0x4a52)] ?_
  decide +kernel

theorem step419454 : Forces 13 101 15 [1,7,5,0,3,0,10,9,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419455 : Forces 13 101 15 [1,7,5,14,3,0,10,9,11,0,4,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step439040 : Forces 13 101 16 [1,7,5,0,3,14,10,9,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439041 : Forces 13 101 16 [1,7,5,15,3,14,10,9,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step439042 : Forces 13 101 16 [1,7,5,0,3,14,10,9,11,15,4,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step419456 : Forces 13 101 15 [1,7,5,0,3,14,10,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step439040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419457 : Forces 13 101 15 [1,7,5,0,3,0,10,9,11,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step379033 : Forces 13 101 14 [1,7,5,0,3,0,10,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step419454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419455⟩, True.intro⟩, step419456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306305 : Forces 13 101 13 [1,7,5,0,3,0,10,9,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step379033
  decide +kernel

theorem step213703 : Forces 13 101 12 [1,7,5,0,3,0,10,9,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step306305
  decide +kernel

theorem step213704 : Forces 13 101 12 [1,7,5,0,3,0,10,9,0,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x4a523463142908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step137108 : Forces 13 101 11 [1,7,5,0,3,0,10,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step213700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213701⟩, True.intro⟩, step213702⟩, True.intro⟩, True.intro⟩, step213703⟩, step213704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213705 : Forces 13 101 12 [1,7,5,0,3,0,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step213706 : Forces 13 101 12 [1,7,5,11,3,0,0,9,10,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step439043 : Forces 13 101 16 [1,7,5,0,3,11,0,9,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439044 : Forces 13 101 16 [1,7,5,15,3,11,0,9,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446955 : Forces 13 101 17 [1,7,5,0,3,11,15,9,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446956 : Forces 13 101 17 [1,7,5,16,3,11,15,9,10,0,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step446957 : Forces 13 101 17 [1,7,5,0,3,11,15,9,10,16,4,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step439045 : Forces 13 101 16 [1,7,5,0,3,11,15,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step446955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439046 : Forces 13 101 16 [1,7,5,0,3,11,0,9,10,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step419458 : Forces 13 101 15 [1,7,5,0,3,11,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step439043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439044⟩, True.intro⟩, True.intro⟩, step439045⟩, True.intro⟩, True.intro⟩, step439046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379034 : Forces 13 101 14 [1,7,5,0,3,11,0,9,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step419458
  decide +kernel

theorem step306306 : Forces 13 101 13 [1,7,5,0,3,11,0,9,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step379034
  decide +kernel

theorem step213707 : Forces 13 101 12 [1,7,5,0,3,11,0,9,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step306306
  decide +kernel

theorem step419459 : Forces 13 101 15 [1,7,5,0,3,0,11,9,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419460 : Forces 13 101 15 [1,7,5,14,3,0,11,9,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step439047 : Forces 13 101 16 [1,7,5,0,3,14,11,9,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439048 : Forces 13 101 16 [1,7,5,15,3,14,11,9,10,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step439049 : Forces 13 101 16 [1,7,5,0,3,14,11,9,10,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step419461 : Forces 13 101 15 [1,7,5,0,3,14,11,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step439047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419462 : Forces 13 101 15 [1,7,5,0,3,0,11,9,10,14,4,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step379035 : Forces 13 101 14 [1,7,5,0,3,0,11,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step419459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419460⟩, True.intro⟩, step419461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306307 : Forces 13 101 13 [1,7,5,0,3,0,11,9,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step379035
  decide +kernel

theorem step213708 : Forces 13 101 12 [1,7,5,0,3,0,11,9,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step306307
  decide +kernel

theorem step213709 : Forces 13 101 12 [1,7,5,0,3,0,0,9,10,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x44d18c5162906),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step137109 : Forces 13 101 11 [1,7,5,0,3,0,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step213705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213706⟩, True.intro⟩, step213707⟩, step213708⟩, True.intro⟩, True.intro⟩, step213709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137110 : Forces 13 101 11 [1,7,5,0,3,0,0,9,0,10,4,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a5044d18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108),(1,p 0x1294913463142108)] ?_
  decide +kernel

theorem step77038 : Forces 13 101 10 [1,7,5,0,3,0,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step137105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137106⟩, True.intro⟩, step137107⟩, step137108⟩, True.intro⟩, step137109⟩, step137110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137111 : Forces 13 101 11 [1,7,5,0,3,0,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step137112 : Forces 13 101 11 [1,7,5,10,3,0,0,0,9,0,4,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step137113 : Forces 13 101 11 [1,7,5,0,3,10,0,0,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step213710 : Forces 13 101 12 [1,7,5,0,3,0,10,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213711 : Forces 13 101 12 [1,7,5,11,3,0,10,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step213712 : Forces 13 101 12 [1,7,5,0,3,11,10,0,9,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524992838841868c41852082902),(4,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step419463 : Forces 13 101 15 [1,7,5,0,3,0,10,11,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419464 : Forces 13 101 15 [1,7,5,14,3,0,10,11,9,0,4,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step439050 : Forces 13 101 16 [1,7,5,0,3,14,10,11,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439051 : Forces 13 101 16 [1,7,5,15,3,14,10,11,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step439052 : Forces 13 101 16 [1,7,5,0,3,14,10,11,9,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step419465 : Forces 13 101 15 [1,7,5,0,3,14,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step439050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419466 : Forces 13 101 15 [1,7,5,0,3,0,10,11,9,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step379036 : Forces 13 101 14 [1,7,5,0,3,0,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step419463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419464⟩, True.intro⟩, step419465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306308 : Forces 13 101 13 [1,7,5,0,3,0,10,11,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step379036
  decide +kernel

theorem step213713 : Forces 13 101 12 [1,7,5,0,3,0,10,11,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step306308
  decide +kernel

theorem step213714 : Forces 13 101 12 [1,7,5,0,3,0,10,0,9,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906),(1,p 0x4210)] ?_
  decide +kernel

theorem step137114 : Forces 13 101 11 [1,7,5,0,3,0,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step213710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213711⟩, True.intro⟩, step213712⟩, True.intro⟩, step213713⟩, True.intro⟩, step213714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213715 : Forces 13 101 12 [1,7,5,0,3,0,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step213716 : Forces 13 101 12 [1,7,5,11,3,0,0,10,9,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step439053 : Forces 13 101 16 [1,7,5,0,3,11,0,10,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439054 : Forces 13 101 16 [1,7,5,15,3,11,0,10,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446958 : Forces 13 101 17 [1,7,5,0,3,11,15,10,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446959 : Forces 13 101 17 [1,7,5,16,3,11,15,10,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step446960 : Forces 13 101 17 [1,7,5,0,3,11,15,10,9,16,4,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step439055 : Forces 13 101 16 [1,7,5,0,3,11,15,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step446958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439056 : Forces 13 101 16 [1,7,5,0,3,11,0,10,9,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step419467 : Forces 13 101 15 [1,7,5,0,3,11,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step439053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439054⟩, True.intro⟩, True.intro⟩, step439055⟩, True.intro⟩, True.intro⟩, step439056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379037 : Forces 13 101 14 [1,7,5,0,3,11,0,10,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step419467
  decide +kernel

theorem step306309 : Forces 13 101 13 [1,7,5,0,3,11,0,10,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step379037
  decide +kernel

theorem step213717 : Forces 13 101 12 [1,7,5,0,3,11,0,10,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step306309
  decide +kernel

theorem step419468 : Forces 13 101 15 [1,7,5,0,3,0,11,10,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419469 : Forces 13 101 15 [1,7,5,14,3,0,11,10,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step439057 : Forces 13 101 16 [1,7,5,0,3,14,11,10,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439058 : Forces 13 101 16 [1,7,5,15,3,14,11,10,9,0,4,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step439059 : Forces 13 101 16 [1,7,5,0,3,14,11,10,9,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step419470 : Forces 13 101 15 [1,7,5,0,3,14,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step439057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439060 : Forces 13 101 16 [1,7,5,0,3,0,11,10,9,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439061 : Forces 13 101 16 [1,7,5,15,3,0,11,10,9,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step439062 : Forces 13 101 16 [1,7,5,0,3,15,11,10,9,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step419471 : Forces 13 101 15 [1,7,5,0,3,0,11,10,9,14,4,2] [] Required := by
  refine splitGap ?_ step439060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439061⟩, True.intro⟩, step439062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379038 : Forces 13 101 14 [1,7,5,0,3,0,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step419468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419469⟩, True.intro⟩, step419470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306310 : Forces 13 101 13 [1,7,5,0,3,0,11,10,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step379038
  decide +kernel

theorem step213718 : Forces 13 101 12 [1,7,5,0,3,0,11,10,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step306310
  decide +kernel

theorem step213719 : Forces 13 101 12 [1,7,5,0,3,0,0,10,9,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x44d18c5162906),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step137115 : Forces 13 101 11 [1,7,5,0,3,0,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step213715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213716⟩, True.intro⟩, step213717⟩, step213718⟩, True.intro⟩, True.intro⟩, step213719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137116 : Forces 13 101 11 [1,7,5,0,3,0,0,0,9,10,4,2] [] Required := by
  refine priced 9999 [(588,p 0x5533c731468a41852082902),(2353,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step77039 : Forces 13 101 10 [1,7,5,0,3,0,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step137111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137112⟩, True.intro⟩, step137113⟩, step137114⟩, step137115⟩, True.intro⟩, step137116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77040 : Forces 13 101 10 [1,7,5,0,3,0,0,0,0,9,4,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step36459 : Forces 13 101 9 [1,7,5,0,3,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step77034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77035⟩, True.intro⟩, step77036⟩, step77037⟩, step77038⟩, step77039⟩, step77040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16365 : Forces 13 101 8 [1,7,5,0,3,0,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step36459
  decide +kernel

theorem step16366 : Forces 13 101 8 [1,0,5,7,3,0,0,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x65965544831439881cc3162882)] ?_
  decide +kernel

end Pure13L101

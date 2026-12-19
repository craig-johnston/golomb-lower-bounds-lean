import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36585 : Forces 13 101 9 [1,0,0,0,3,0,7,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step137533 : Forces 13 101 11 [1,8,0,0,3,0,7,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step214331 : Forces 13 101 12 [1,8,10,0,3,0,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step306858 : Forces 13 101 13 [1,8,10,11,3,0,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step306859 : Forces 13 101 13 [1,8,10,11,3,12,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step306860 : Forces 13 101 13 [1,8,10,11,3,0,7,12,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step306861 : Forces 13 101 13 [1,8,10,11,3,0,7,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step214332 : Forces 13 101 12 [1,8,10,11,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306859⟩, True.intro⟩, step306860⟩, True.intro⟩, step306861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214333 : Forces 13 101 12 [1,8,10,0,3,11,7,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step214334 : Forces 13 101 12 [1,8,10,0,3,0,7,11,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step214335 : Forces 13 101 12 [1,8,10,0,3,0,7,0,5,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458a41842082102),(1,p 0x990838f1cc5162106),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step137534 : Forces 13 101 11 [1,8,10,0,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214332⟩, True.intro⟩, step214333⟩, True.intro⟩, step214334⟩, True.intro⟩, step214335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214336 : Forces 13 101 12 [1,8,0,10,3,0,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306862 : Forces 13 101 13 [1,8,11,10,3,0,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step306863 : Forces 13 101 13 [1,8,11,10,3,12,7,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step306864 : Forces 13 101 13 [1,8,11,10,3,0,7,12,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step306865 : Forces 13 101 13 [1,8,11,10,3,0,7,0,5,12,4,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step214337 : Forces 13 101 12 [1,8,11,10,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306863⟩, True.intro⟩, step306864⟩, True.intro⟩, step306865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306866 : Forces 13 101 13 [1,8,0,10,3,11,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306867 : Forces 13 101 13 [1,8,12,10,3,11,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step306868 : Forces 13 101 13 [1,8,0,10,3,11,7,12,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step306869 : Forces 13 101 13 [1,8,0,10,3,11,7,0,5,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step214338 : Forces 13 101 12 [1,8,0,10,3,11,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306868⟩, True.intro⟩, step306869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214339 : Forces 13 101 12 [1,8,0,10,3,0,7,11,5,0,4,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c9314398834518828c2)] ?_
  decide +kernel

theorem step214340 : Forces 13 101 12 [1,8,0,10,3,0,7,0,5,11,4,2] [] Required := by
  refine priced 10004 [(417,p 0x325a0e4c831439882c518828c2),(1250,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step137535 : Forces 13 101 11 [1,8,0,10,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214337⟩, True.intro⟩, True.intro⟩, step214338⟩, True.intro⟩, step214339⟩, True.intro⟩, step214340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214341 : Forces 13 101 12 [1,8,0,0,3,10,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step214342 : Forces 13 101 12 [1,8,11,0,3,10,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step306870 : Forces 13 101 13 [1,8,0,11,3,10,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306871 : Forces 13 101 13 [1,8,12,11,3,10,7,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step306872 : Forces 13 101 13 [1,8,0,11,3,10,7,12,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step306873 : Forces 13 101 13 [1,8,0,11,3,10,7,0,5,12,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step214343 : Forces 13 101 12 [1,8,0,11,3,10,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306872⟩, True.intro⟩, step306873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214344 : Forces 13 101 12 [1,8,0,0,3,10,7,11,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2)] ?_
  decide +kernel

theorem step214345 : Forces 13 101 12 [1,8,0,0,3,10,7,0,5,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step137536 : Forces 13 101 11 [1,8,0,0,3,10,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214342⟩, step214343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214344⟩, True.intro⟩, step214345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137537 : Forces 13 101 11 [1,8,0,0,3,0,7,10,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f34518828c2),(454,p 0x19314918a40a51c992628f34518828c2)] ?_
  decide +kernel

theorem step137538 : Forces 13 101 11 [1,8,0,0,3,0,7,0,5,10,4,2] [] Required := by
  refine priced 10001 [(294,p 0x64c41c992628f2c518828c2),(1177,p 0x4c941c78e628d2c318818c2),(294,p 0x4c941c78e628b2c318818c2)] ?_
  decide +kernel

theorem step77332 : Forces 13 101 10 [1,8,0,0,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137534⟩, step137535⟩, True.intro⟩, step137536⟩, True.intro⟩, step137537⟩, True.intro⟩, step137538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36586 : Forces 13 101 9 [1,8,0,0,3,0,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77332
  decide +kernel

theorem step77333 : Forces 13 101 10 [1,0,8,0,3,0,7,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step214346 : Forces 13 101 12 [1,9,8,0,3,0,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step214347 : Forces 13 101 12 [1,9,8,11,3,0,7,0,5,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c89062873103186),(1053,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step214348 : Forces 13 101 12 [1,9,8,0,3,11,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step214349 : Forces 13 101 12 [1,9,8,0,3,0,7,11,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step214350 : Forces 13 101 12 [1,9,8,0,3,0,7,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137539 : Forces 13 101 11 [1,9,8,0,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214347⟩, True.intro⟩, step214348⟩, True.intro⟩, step214349⟩, True.intro⟩, step214350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77334 : Forces 13 101 10 [1,9,8,0,3,0,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137539
  decide +kernel

theorem step77335 : Forces 13 101 10 [1,0,8,9,3,0,7,0,5,0,4,2] [] Required := by
  refine priced 10004 [(89,p 0x19314932520e4c9314498820c31e3882),(655,p 0x19314932520e448314398818c3162882),(89,p 0x1931492a4a0e448314398818c3162882),(323,p 0xc98a49325071e398a18c4162882),(200,p 0x21080a1082)] ?_
  decide +kernel

theorem step137540 : Forces 13 101 11 [1,0,8,0,3,9,7,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137541 : Forces 13 101 11 [1,10,8,0,3,9,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step137542 : Forces 13 101 11 [1,0,8,10,3,9,7,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step137543 : Forces 13 101 11 [1,0,8,0,3,9,7,10,5,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x326292314814a38f1c831a3082),(1177,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step137544 : Forces 13 101 11 [1,0,8,0,3,9,7,0,5,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step77336 : Forces 13 101 10 [1,0,8,0,3,9,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137541⟩, True.intro⟩, step137542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137543⟩, True.intro⟩, step137544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77337 : Forces 13 101 10 [1,0,8,0,3,0,7,9,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step77338 : Forces 13 101 10 [1,0,8,0,3,0,7,0,5,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36587 : Forces 13 101 9 [1,0,8,0,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step77333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77334⟩, True.intro⟩, step77335⟩, True.intro⟩, step77336⟩, True.intro⟩, step77337⟩, True.intro⟩, step77338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77339 : Forces 13 101 10 [1,0,0,8,3,0,7,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step306874 : Forces 13 101 13 [1,9,0,8,3,0,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306875 : Forces 13 101 13 [1,9,12,8,3,0,7,0,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step379450 : Forces 13 101 14 [1,9,0,8,3,12,7,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379451 : Forces 13 101 14 [1,9,13,8,3,12,7,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step379452 : Forces 13 101 14 [1,9,0,8,3,12,7,13,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step379453 : Forces 13 101 14 [1,9,0,8,3,12,7,0,5,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306876 : Forces 13 101 13 [1,9,0,8,3,12,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379452⟩, True.intro⟩, step379453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306877 : Forces 13 101 13 [1,9,0,8,3,0,7,12,5,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c8314398834518828c2),(527,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step306878 : Forces 13 101 13 [1,9,0,8,3,0,7,0,5,12,4,2] [] Required := by
  refine priced 20 [(1,p 0x325a0e4c8314398834518828c2),(2,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step214351 : Forces 13 101 12 [1,9,0,8,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306875⟩, True.intro⟩, True.intro⟩, step306876⟩, True.intro⟩, step306877⟩, True.intro⟩, step306878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137545 : Forces 13 101 11 [1,9,0,8,3,0,7,0,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step214351
  decide +kernel

theorem step77340 : Forces 13 101 10 [1,9,0,8,3,0,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137545
  decide +kernel

theorem step77341 : Forces 13 101 10 [1,0,9,8,3,0,7,0,5,0,4,2] [] Required := by
  refine priced 10004 [(89,p 0x19314932520e4c9314498820c31e3882),(655,p 0x19314932520e448314398818c3162882),(89,p 0x1931492a4a0e448314398818c3162882),(323,p 0xc98a49325071e398a18c4162882),(200,p 0x21080a1082)] ?_
  decide +kernel

theorem step77342 : Forces 13 101 10 [1,0,0,8,3,9,7,0,5,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x19314932520e250612828841079a3082),(109,p 0x3262924c841c58e1882),(217,p 0xc96a48942038a1082)] ?_
  decide +kernel

theorem step77343 : Forces 13 101 10 [1,0,0,8,3,0,7,9,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step77344 : Forces 13 101 10 [1,0,0,8,3,0,7,0,5,9,4,2] [] Required := by
  refine priced 10 [(2,p 0x54941c78e628631058e1882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step36588 : Forces 13 101 9 [1,0,0,8,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step77339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77340⟩, step77341⟩, True.intro⟩, True.intro⟩, step77342⟩, True.intro⟩, step77343⟩, True.intro⟩, step77344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77345 : Forces 13 101 10 [1,0,0,0,3,8,7,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step306879 : Forces 13 101 13 [1,9,0,0,3,8,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step379454 : Forces 13 101 14 [1,9,12,0,3,8,7,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379455 : Forces 13 101 14 [1,9,12,13,3,8,7,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step379456 : Forces 13 101 14 [1,9,12,0,3,8,7,13,5,0,4,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step379457 : Forces 13 101 14 [1,9,12,0,3,8,7,0,5,13,4,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step306880 : Forces 13 101 13 [1,9,12,0,3,8,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379456⟩, True.intro⟩, step379457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306881 : Forces 13 101 13 [1,9,0,12,3,8,7,0,5,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step306882 : Forces 13 101 13 [1,9,0,0,3,8,7,12,5,0,4,2] [] Required := by
  refine priced 17 [(1,p 0x326292314814a38f34518828c2),(1,p 0x19314914a40f2c318818c2)] ?_
  decide +kernel

theorem step306883 : Forces 13 101 13 [1,9,0,0,3,8,7,0,5,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step214352 : Forces 13 101 12 [1,9,0,0,3,8,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306880⟩, step306881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306882⟩, True.intro⟩, step306883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137546 : Forces 13 101 11 [1,9,0,0,3,8,7,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step214352
  decide +kernel

theorem step77346 : Forces 13 101 10 [1,9,0,0,3,8,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137546
  decide +kernel

theorem step137547 : Forces 13 101 11 [1,0,9,0,3,8,7,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137548 : Forces 13 101 11 [1,10,9,0,3,8,7,0,5,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step137549 : Forces 13 101 11 [1,0,9,10,3,8,7,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step137550 : Forces 13 101 11 [1,0,9,0,3,8,7,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step137551 : Forces 13 101 11 [1,0,9,0,3,8,7,0,5,10,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step77347 : Forces 13 101 10 [1,0,9,0,3,8,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137548⟩, True.intro⟩, step137549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137550⟩, True.intro⟩, step137551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77348 : Forces 13 101 10 [1,0,0,9,3,8,7,0,5,0,4,2] [] Required := by
  refine priced 5000 [(326,p 0x19314932520e250612828841079a3082),(109,p 0x3262924c841c58e1882),(217,p 0xc96a48942038a1082)] ?_
  decide +kernel

theorem step77349 : Forces 13 101 10 [1,0,0,0,3,8,7,9,5,0,4,2] [] Required := by
  refine priced 10001 [(684,p 0x32629231481e6962882),(342,p 0x32629231481a68e1882),(85,p 0x32629231481a58e1882),(684,p 0x38a1082)] ?_
  decide +kernel

theorem step77350 : Forces 13 101 10 [1,0,0,0,3,8,7,0,5,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step36589 : Forces 13 101 9 [1,0,0,0,3,8,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step77345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77346⟩, step77347⟩, step77348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77349⟩, True.intro⟩, step77350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36590 : Forces 13 101 9 [1,0,0,0,3,0,7,8,5,0,4,2] [] Required := by
  refine priced 9997 [(625,p 0x326292314818a39324c5227962882),(208,p 0x326292314818a39324c51a5962882),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step36591 : Forces 13 101 9 [1,0,0,0,3,0,7,0,5,8,4,2] [] Required := by
  refine priced 10000 [(192,p 0xc98839320c51e5962882),(770,p 0xa92838f1cc51e58e1882),(256,p 0x990838f18c51658e1882),(961,p 0x990838f18c51638e1882),(257,p 0x1638a1082)] ?_
  decide +kernel

theorem step16401 : Forces 13 101 8 [1,0,0,0,3,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step36585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36586⟩, step36587⟩, step36588⟩, True.intro⟩, step36589⟩, True.intro⟩, step36590⟩, True.intro⟩, step36591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16402 : Forces 13 101 8 [1,0,0,0,3,0,0,7,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step16403 : Forces 13 101 8 [1,0,0,0,3,0,0,0,5,7,4,2] [] Required := by
  refine priced 9998 [(105,p 0x1955320c51e6962882),(489,p 0x194d320c51e5962882),(105,p 0x194cf1cc51e5962882),(175,p 0x1344f1cc51a58e1882),(839,p 0x1344f18c51638e1882),(175,p 0x113cf18c51638a1082)] ?_
  decide +kernel

end Pure13L101

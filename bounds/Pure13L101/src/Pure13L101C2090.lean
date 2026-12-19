import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20943 : Forces 13 101 8 [3,0,1,0,0,5,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step20944 : Forces 13 101 8 [3,7,1,0,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x174d33c73986922106)] ?_
  decide +kernel

theorem step20945 : Forces 13 101 8 [3,0,1,7,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(198,p 0x6596592ce622414820a31a3082),(39,p 0x65965724e61e39481ca3162882),(237,p 0x6595d520e61e314818a3162882),(40,p 0x6595d320e61e314818a3122082),(277,p 0x6594d320e61e314814a3122082),(39,p 0x6594d320e61a314814a3122082),(296,p 0x6554d120e61a294814a3122082),(317,p 0x32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step48030 : Forces 13 101 9 [3,0,1,0,7,5,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step48031 : Forces 13 101 9 [3,8,1,0,7,5,0,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step48032 : Forces 13 101 9 [3,0,1,8,7,5,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step48033 : Forces 13 101 9 [3,0,1,0,7,5,8,0,0,0,4,2] [] Required := by
  refine priced 10000 [(510,p 0x32cb2520e250612828f1c831a3082),(204,p 0x19653210710830b14830e1882),(204,p 0xcb2990838910830e1882),(817,p 0xca6990838910830e1882)] ?_
  decide +kernel

theorem step48034 : Forces 13 101 9 [3,0,1,0,7,5,0,8,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e610728d1883162882),(834,p 0x3299294111ce60e728910830e1882)] ?_
  decide +kernel

theorem step98273 : Forces 13 101 10 [3,0,1,0,7,5,0,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step98274 : Forces 13 101 10 [3,9,1,0,7,5,0,0,8,0,4,2] [] Required := by
  refine collision 0 2 4 6 12 ?_
  decide +kernel

theorem step98275 : Forces 13 101 10 [3,0,1,9,7,5,0,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step98276 : Forces 13 101 10 [3,0,1,0,7,5,9,0,8,0,4,2] [] Required := by
  refine priced 10000 [(484,p 0x19314932520e250612828f1c831a3082),(645,p 0xc98a493250710830b14830e1882),(161,p 0x64b524990838b14830e1882),(484,p 0x529421080e1882)] ?_
  decide +kernel

theorem step98277 : Forces 13 101 10 [3,0,1,0,7,5,0,9,8,0,4,2] [] Required := by
  refine priced 10000 [(1000,p 0x19314918a41324e612728d1883162882),(111,p 0xc98a4911ce60e1882),(333,p 0x14a50f1ce60e1882)] ?_
  decide +kernel

theorem step98278 : Forces 13 101 10 [3,0,1,0,7,5,0,0,8,9,4,2] [] Required := by
  refine priced 10003 [(556,p 0x65324e610728d1883162882),(555,p 0x4d320e60e728b1483122082),(556,p 0x4d11ce60e728910830e1882)] ?_
  decide +kernel

theorem step48035 : Forces 13 101 9 [3,0,1,0,7,5,0,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step98273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98274⟩, True.intro⟩, step98275⟩, True.intro⟩, True.intro⟩, step98276⟩, step98277⟩, True.intro⟩, step98278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48036 : Forces 13 101 9 [3,0,1,0,7,5,0,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step20946 : Forces 13 101 8 [3,0,1,0,7,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48031⟩, True.intro⟩, step48032⟩, True.intro⟩, True.intro⟩, step48033⟩, step48034⟩, step48035⟩, step48036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20947 : Forces 13 101 8 [3,0,1,0,0,5,7,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c4a0c3cd1883122082),(1,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step20948 : Forces 13 101 8 [3,0,1,0,0,5,0,7,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x65931282649cc44d1883162882),(454,p 0x65929282649cc44d1883122082),(909,p 0x65325282239cc34910830e1882)] ?_
  decide +kernel

theorem step48037 : Forces 13 101 9 [3,0,1,0,0,5,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step48038 : Forces 13 101 9 [3,8,1,0,0,5,0,0,7,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x16a5133c73986922106)] ?_
  decide +kernel

theorem step48039 : Forces 13 101 9 [3,0,1,8,0,5,0,0,7,0,4,2] [] Required := by
  refine priced 10002 [(1250,p 0x32629255324e61e314818a3122082),(313,p 0x3252924d11ce61a294814a3122082),(312,p 0x44739c1884)] ?_
  decide +kernel

theorem step98279 : Forces 13 101 10 [3,0,1,0,8,5,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step98280 : Forces 13 101 10 [3,9,1,0,8,5,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step98281 : Forces 13 101 10 [3,0,1,9,8,5,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step98282 : Forces 13 101 10 [3,0,1,0,8,5,9,0,7,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x19314932520e250612828f1c831a3082),(1111,p 0x64a524990838910830e1882)] ?_
  decide +kernel

theorem step98283 : Forces 13 101 10 [3,0,1,0,8,5,0,9,7,0,4,2] [] Required := by
  refine priced 10000 [(1000,p 0x19314918a41324e612728d1883162882),(111,p 0xc98a4911ce60e1882),(333,p 0x14a50f1ce60e1882)] ?_
  decide +kernel

theorem step98284 : Forces 13 101 10 [3,0,1,0,8,5,0,0,7,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step48040 : Forces 13 101 9 [3,0,1,0,8,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step98279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98280⟩, True.intro⟩, step98281⟩, True.intro⟩, True.intro⟩, step98282⟩, step98283⟩, True.intro⟩, step98284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98285 : Forces 13 101 10 [3,0,1,0,0,5,8,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step98286 : Forces 13 101 10 [3,9,1,0,0,5,8,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step98287 : Forces 13 101 10 [3,0,1,9,0,5,8,0,7,0,4,2] [] Required := by
  refine priced 10002 [(139,p 0x19314932620e290626494824a31e3882),(69,p 0x193149264a0e25061e314818a3122082),(1250,p 0xc98a493250710830f18a4122082),(70,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step98288 : Forces 13 101 10 [3,0,1,0,9,5,8,0,7,0,4,2] [] Required := by
  refine priced 10002 [(652,p 0x1931492a4a0e250610828d1883122082),(435,p 0xc98a493250712830d1883122082),(652,p 0x64a524990838910830e1882),(218,p 0x529421080e1882)] ?_
  decide +kernel

theorem step98289 : Forces 13 101 10 [3,0,1,0,0,5,8,9,7,0,4,2] [] Required := by
  refine priced 10003 [(556,p 0x64c524629044d1883162882),(555,p 0x3262923cb1483122082),(556,p 0x62943c910830e1882)] ?_
  decide +kernel

theorem step98290 : Forces 13 101 10 [3,0,1,0,0,5,8,0,7,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step48041 : Forces 13 101 9 [3,0,1,0,0,5,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step98285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98286⟩, True.intro⟩, step98287⟩, step98288⟩, True.intro⟩, True.intro⟩, step98289⟩, True.intro⟩, step98290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48042 : Forces 13 101 9 [3,0,1,0,0,5,0,8,7,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d1883122082)] ?_
  decide +kernel

theorem step48043 : Forces 13 101 9 [3,0,1,0,0,5,0,0,7,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step20949 : Forces 13 101 8 [3,0,1,0,0,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step48037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48038⟩, True.intro⟩, step48039⟩, step48040⟩, True.intro⟩, step48041⟩, step48042⟩, True.intro⟩, step48043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20950 : Forces 13 101 8 [3,0,1,0,0,5,0,0,0,7,4,2] [] Required := by
  refine priced 10001 [(175,p 0x32ca641cc3cd1883162082),(351,p 0x32ca641cc3cd1883122082),(176,p 0x32aa241cc3cd1883122082),(702,p 0x329a241cc3cb14830e1882),(584,p 0x268a241cc34910830e1882),(117,p 0x9a239ce34910830e1882)] ?_
  decide +kernel

theorem step9438 : Forces 13 101 7 [3,0,1,0,0,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step20943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20944⟩, True.intro⟩, step20945⟩, step20946⟩, True.intro⟩, step20947⟩, step20948⟩, step20949⟩, step20950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3630 : Forces 13 101 6 [3,0,1,0,0,5,0,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9438
  decide +kernel

theorem step20951 : Forces 13 101 8 [3,0,1,0,0,0,5,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step20952 : Forces 13 101 8 [3,7,1,0,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 16 [(2,p 0x6594c941c89e58a41852082102),(1,p 0x5d344841c7962108),(1,p 0x55344841c7962108),(1,p 0x55321081a294a),(1,p 0x4c8420294a)] ?_
  decide +kernel

theorem step20953 : Forces 13 101 8 [3,0,1,7,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 10004 [(198,p 0x65964c41cba2414820a31a3082),(39,p 0x65964b41c99e39481ca3162882),(237,p 0x6595ca41c89e314818a3162882),(40,p 0x6595c941c89e314818a3122082),(277,p 0x6594c941c89e314814a3122082),(39,p 0x6594c941c89a314814a3122082),(296,p 0x6554c841c89a294814a3122082),(317,p 0x32aa6420e44d14a4122082)] ?_
  decide +kernel

theorem step48044 : Forces 13 101 9 [3,0,1,0,7,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step48045 : Forces 13 101 9 [3,8,1,0,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x32ca64a0e44731458a41842082102),(834,p 0x32aa64a0e44731458a41842082102),(1666,p 0x154c8420318c)] ?_
  decide +kernel

theorem step48046 : Forces 13 101 9 [3,0,1,8,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48047 : Forces 13 101 9 [3,0,1,0,7,8,5,0,0,0,4,2] [] Required := by
  refine priced 10002 [(233,p 0x32cb2520e250612828f1c831a2882),(232,p 0x32ca64a0e250610828d1883162082),(698,p 0x19653250710830b1483121882),(697,p 0xca6990838910830e1882)] ?_
  decide +kernel

theorem step98291 : Forces 13 101 10 [3,0,1,0,7,0,5,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step98292 : Forces 13 101 10 [3,9,1,0,7,0,5,8,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step98293 : Forces 13 101 10 [3,0,1,9,7,0,5,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step98294 : Forces 13 101 10 [3,0,1,0,7,9,5,8,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step98295 : Forces 13 101 10 [3,0,1,0,7,0,5,8,9,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98296 : Forces 13 101 10 [3,0,1,0,7,0,5,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48048 : Forces 13 101 9 [3,0,1,0,7,0,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step98291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98292⟩, True.intro⟩, step98293⟩, True.intro⟩, step98294⟩, True.intro⟩, True.intro⟩, step98295⟩, step98296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98297 : Forces 13 101 10 [3,0,1,0,7,0,5,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step98298 : Forces 13 101 10 [3,9,1,0,7,0,5,0,8,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step98299 : Forces 13 101 10 [3,0,1,9,7,0,5,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step98300 : Forces 13 101 10 [3,0,1,0,7,9,5,0,8,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x19314932520e250612828f1c831a2882),(454,p 0xc98a493250710830b1483121882),(455,p 0xc98a493250710830b14830e1882)] ?_
  decide +kernel

theorem step98301 : Forces 13 101 10 [3,0,1,0,7,0,5,9,8,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98302 : Forces 13 101 10 [3,0,1,0,7,0,5,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step48049 : Forces 13 101 9 [3,0,1,0,7,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step98297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98298⟩, True.intro⟩, step98299⟩, True.intro⟩, step98300⟩, True.intro⟩, step98301⟩, True.intro⟩, step98302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48050 : Forces 13 101 9 [3,0,1,0,7,0,5,0,0,8,4,2] [] Required := by
  refine priced 10000 [(408,p 0x1964c41c990628f1c83162882),(68,p 0x194c841c88e628b1483122082),(68,p 0x194c841c88e628b1483121882),(544,p 0x194c841c88e628b14830e1882),(68,p 0x194c841c78e628b14830e1882),(68,p 0x1544841c78c628b14830e1882),(817,p 0x4d121070e630910830e1882)] ?_
  decide +kernel

theorem step20954 : Forces 13 101 8 [3,0,1,0,7,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48045⟩, True.intro⟩, step48046⟩, True.intro⟩, step48047⟩, True.intro⟩, step48048⟩, step48049⟩, step48050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20955 : Forces 13 101 8 [3,0,1,0,0,7,5,0,0,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6594c941c4a0c44d1883122082),(1,p 0x6594c941c420c3cb1483122082),(1,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step48051 : Forces 13 101 9 [3,0,1,0,0,0,5,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step48052 : Forces 13 101 9 [3,8,1,0,0,0,5,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step48053 : Forces 13 101 9 [3,0,1,8,0,0,5,7,0,0,4,2] [] Required := by
  refine priced 10004 [(198,p 0x32c98940c49cba2414820a31a3082),(39,p 0x32c98940b49c99e39481ca3162882),(237,p 0x32c96940a49c89e314818a3162882),(40,p 0x32c96940949c89e314818a3122082),(277,p 0x32c92940949c89e314814a3122082),(39,p 0x32c92940949c89a314814a3122082),(296,p 0x195494a089a294814a3122082),(317,p 0xcaa4a5044d14a4122082)] ?_
  decide +kernel

theorem step98303 : Forces 13 101 10 [3,0,1,0,8,0,5,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step98304 : Forces 13 101 10 [3,9,1,0,8,0,5,7,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 12 ?_
  decide +kernel

theorem step98305 : Forces 13 101 10 [3,0,1,9,8,0,5,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step98306 : Forces 13 101 10 [3,0,1,0,8,9,5,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step98307 : Forces 13 101 10 [3,0,1,0,8,0,5,7,9,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98308 : Forces 13 101 10 [3,0,1,0,8,0,5,7,0,9,4,2] [] Required := by
  refine priced 10003 [(135,p 0xc98940c49ca92629120831a2882),(179,p 0xc98940c49ca92628f1c83162882),(134,p 0xc98940c49c990628f1c83162882),(180,p 0xc98940c49c990628d1883162882),(1211,p 0x25290e630910830e1882)] ?_
  decide +kernel

theorem step48054 : Forces 13 101 9 [3,0,1,0,8,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step98303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98304⟩, True.intro⟩, step98305⟩, True.intro⟩, step98306⟩, True.intro⟩, True.intro⟩, step98307⟩, step98308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48055 : Forces 13 101 9 [3,0,1,0,0,8,5,7,0,0,4,2] [] Required := by
  refine priced 9999 [(476,p 0x32c98940c49c624c4d120831a3082),(953,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step48056 : Forces 13 101 9 [3,0,1,0,0,0,5,7,8,0,4,2] [] Required := by
  refine priced 9999 [(857,p 0x326292314816a39344d1883162882),(143,p 0xc94a49134910830e1882),(571,p 0xf34910830e1882)] ?_
  decide +kernel

theorem step48057 : Forces 13 101 9 [3,0,1,0,0,0,5,7,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step20956 : Forces 13 101 8 [3,0,1,0,0,0,5,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step48051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48052⟩, True.intro⟩, step48053⟩, step48054⟩, step48055⟩, True.intro⟩, True.intro⟩, step48056⟩, step48057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20957 : Forces 13 101 8 [3,0,1,0,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(333,p 0x64c524c9883934cf1c831a2882),(667,p 0x64c52499283913cb1483122082),(333,p 0x64c52499283913cb1483121882),(334,p 0x10840f14a50e1882)] ?_
  decide +kernel

theorem step20958 : Forces 13 101 8 [3,0,1,0,0,0,5,0,0,7,4,2] [] Required := by
  refine priced 10000 [(493,p 0x32c98839344f1c83162882),(70,p 0x3299283913cd1483122082),(141,p 0x3299083913cb1483122082),(71,p 0x3299083913cb14830e1882),(70,p 0x2e990838f3cb14830e1882),(70,p 0x2e990838f3cb10830e1882),(423,p 0x2a890838f3c910830e1882),(141,p 0x2a890838f34910830e1882),(422,p 0x26890838d2c910830e1882)] ?_
  decide +kernel

theorem step9439 : Forces 13 101 7 [3,0,1,0,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step20951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20952⟩, True.intro⟩, step20953⟩, step20954⟩, step20955⟩, True.intro⟩, step20956⟩, step20957⟩, step20958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3631 : Forces 13 101 6 [3,0,1,0,0,0,5,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9439
  decide +kernel

theorem step20959 : Forces 13 101 8 [3,0,1,0,0,0,0,5,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step20960 : Forces 13 101 8 [3,7,1,0,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a089a6922106),(1,p 0x154c94a089a5922106),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step20961 : Forces 13 101 8 [3,0,1,7,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 10004 [(198,p 0x659312832ba2414820a31a3082),(39,p 0x65931282e99e39481ca3162882),(237,p 0x6592d282a89e314818a3162882),(40,p 0x6592d282689e314818a3122082),(277,p 0x65925282689e314814a3122082),(39,p 0x65925282689a314814a3122082),(296,p 0x65525282289a294814a3122082),(317,p 0x32a92941144d14a4122082)] ?_
  decide +kernel

theorem step48058 : Forces 13 101 9 [3,0,1,0,7,0,0,5,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step48059 : Forces 13 101 9 [3,8,1,0,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(909,p 0x32c98941344831468c41852082902),(455,p 0xca64a5044f18c5122106),(454,p 0x5494a489a318a),(455,p 0x252922318c),(454,p 0x39ce)] ?_
  decide +kernel

theorem step48060 : Forces 13 101 9 [3,0,1,8,7,0,0,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step48061 : Forces 13 101 9 [3,0,1,0,7,8,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e610728d1883162882),(834,p 0x3299294111ce60e728910830e1882)] ?_
  decide +kernel

theorem step98309 : Forces 13 101 10 [3,0,1,0,7,0,8,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step98310 : Forces 13 101 10 [3,9,1,0,7,0,8,5,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step98311 : Forces 13 101 10 [3,0,1,9,7,0,8,5,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step98312 : Forces 13 101 10 [3,0,1,0,7,9,8,5,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step98313 : Forces 13 101 10 [3,0,1,0,7,0,8,5,9,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98314 : Forces 13 101 10 [3,0,1,0,7,0,8,5,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48062 : Forces 13 101 9 [3,0,1,0,7,0,8,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step98309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98310⟩, True.intro⟩, step98311⟩, True.intro⟩, step98312⟩, True.intro⟩, True.intro⟩, step98313⟩, step98314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48063 : Forces 13 101 9 [3,0,1,0,7,0,0,5,8,0,4,2] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48064 : Forces 13 101 9 [3,0,1,0,7,0,0,5,0,8,4,2] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step20962 : Forces 13 101 8 [3,0,1,0,7,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step48058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48059⟩, True.intro⟩, step48060⟩, True.intro⟩, step48061⟩, step48062⟩, True.intro⟩, step48063⟩, step48064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20963 : Forces 13 101 8 [3,0,1,0,0,7,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x65931282649cc44d1883162882),(454,p 0x65929282649cc44d1883122082),(909,p 0x65325282239cc34910830e1882)] ?_
  decide +kernel

theorem step20964 : Forces 13 101 8 [3,0,1,0,0,0,7,5,0,0,4,2] [] Required := by
  refine priced 10000 [(588,p 0x659312814939344d1883162882),(588,p 0x65525281293913cb1483121882),(589,p 0x32992940f34910830e1882)] ?_
  decide +kernel

theorem step20965 : Forces 13 101 8 [3,0,1,0,0,0,0,5,7,0,4,2] [] Required := by
  refine priced 10000 [(909,p 0x64c524629055344d1883162882),(227,p 0x3252924d13491083122082),(228,p 0x44f18a50e1882)] ?_
  decide +kernel

theorem step20966 : Forces 13 101 8 [3,0,1,0,0,0,0,5,0,7,4,2] [] Required := by
  refine priced 10000 [(351,p 0x3262505d144d1883162882),(526,p 0x3262504d144d1883162082),(263,p 0x2a4a5045134910830e1882),(264,p 0x4a5245134910830e1882),(263,p 0x4a5244f34910830e1882),(87,p 0x4a5244d2c910830e1882),(88,p 0x739c294a)] ?_
  decide +kernel

theorem step9440 : Forces 13 101 7 [3,0,1,0,0,0,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step20959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20960⟩, True.intro⟩, step20961⟩, step20962⟩, step20963⟩, step20964⟩, True.intro⟩, step20965⟩, step20966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3632 : Forces 13 101 6 [3,0,1,0,0,0,0,5,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9440
  decide +kernel

end Pure13L101

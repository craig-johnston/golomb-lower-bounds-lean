import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9373 : Forces 13 101 7 [2,0,1,0,5,0,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step9374 : Forces 13 101 7 [2,6,1,0,5,0,0,0,0,0,4,3] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step9375 : Forces 13 101 7 [2,0,1,6,5,0,0,0,0,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9376 : Forces 13 101 7 [2,0,1,0,5,6,0,0,0,0,4,3] [] Required := by
  refine priced 9999 [(500,p 0x65965524e612728f1c831a3082),(333,p 0x65965324e610728d1883162082),(667,p 0x65344f1ce60e1882)] ?_
  decide +kernel

theorem step47932 : Forces 13 101 9 [2,0,1,0,5,0,6,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step47933 : Forces 13 101 9 [2,8,1,0,5,0,6,0,0,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32ca64a0e44731458a41852082102),(1,p 0x329a6420e3c731458a41842082102),(1,p 0x55344841c318c),(4,p 0x154c8420318c),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step47934 : Forces 13 101 9 [2,0,1,8,5,0,6,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step47935 : Forces 13 101 9 [2,0,1,0,5,8,6,0,0,0,4,3] [] Required := by
  refine priced 10001 [(366,p 0x32cb2520e250612828f1c831a3082),(610,p 0x19653250710830b14830e1882),(487,p 0x19553210710830b14830e1882),(122,p 0xca6890838b14830e1882),(366,p 0x55321080e1882)] ?_
  decide +kernel

theorem step98165 : Forces 13 101 10 [2,0,1,0,5,0,6,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step98166 : Forces 13 101 10 [2,9,1,0,5,0,6,8,0,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x1964a4a04a4e44831458a41852082902),(715,p 0x195494a04a4e44731458a41842082102),(2142,p 0x5494a4318c)] ?_
  decide +kernel

theorem step98167 : Forces 13 101 10 [2,0,1,9,5,0,6,8,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step98168 : Forces 13 101 10 [2,0,1,0,5,9,6,8,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step98169 : Forces 13 101 10 [2,0,1,0,5,0,6,8,9,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step98170 : Forces 13 101 10 [2,0,1,0,5,0,6,8,0,9,4,3] [] Required := by
  refine priced 20 [(1,p 0xc98940b49c890628d1883162882),(1,p 0xb92940949c88e628b14830e1882),(1,p 0x5494a078e628b14830e1882),(1,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step47936 : Forces 13 101 9 [2,0,1,0,5,0,6,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step98165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98166⟩, True.intro⟩, step98167⟩, True.intro⟩, step98168⟩, True.intro⟩, True.intro⟩, step98169⟩, step98170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98171 : Forces 13 101 10 [2,0,1,0,5,0,6,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step98172 : Forces 13 101 10 [2,9,1,0,5,0,6,0,8,0,4,3] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e3c731458a41852082102),(556,p 0x64c524992838f1cc5162906),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step98173 : Forces 13 101 10 [2,0,1,9,5,0,6,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step98174 : Forces 13 101 10 [2,0,1,0,5,9,6,0,8,0,4,3] [] Required := by
  refine priced 10000 [(484,p 0x19314932520e250612828f1c831a3082),(645,p 0xc98a493250710830b14830e1882),(161,p 0x64b524990838b14830e1882),(484,p 0x529421080e1882)] ?_
  decide +kernel

theorem step98175 : Forces 13 101 10 [2,0,1,0,5,0,6,9,8,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step98176 : Forces 13 101 10 [2,0,1,0,5,0,6,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step47937 : Forces 13 101 9 [2,0,1,0,5,0,6,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step98171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98172⟩, True.intro⟩, step98173⟩, True.intro⟩, step98174⟩, True.intro⟩, step98175⟩, True.intro⟩, step98176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47938 : Forces 13 101 9 [2,0,1,0,5,0,6,0,0,8,4,3] [] Required := by
  refine priced 10000 [(833,p 0x194c941c78e628b14830e1882),(1667,p 0x154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step20925 : Forces 13 101 8 [2,0,1,0,5,0,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step47932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47933⟩, True.intro⟩, step47934⟩, True.intro⟩, step47935⟩, True.intro⟩, step47936⟩, step47937⟩, step47938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9377 : Forces 13 101 7 [2,0,1,0,5,0,6,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20925
  decide +kernel

theorem step47939 : Forces 13 101 9 [2,0,1,0,5,0,0,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step47940 : Forces 13 101 9 [2,8,1,0,5,0,0,6,0,0,4,3] [] Required := by
  refine priced 10000 [(909,p 0x32c98941344831468c41852082902),(455,p 0xca64a5044f18c5122106),(454,p 0x5494a489a318a),(455,p 0x252922318c),(454,p 0x39ce)] ?_
  decide +kernel

theorem step47941 : Forces 13 101 9 [2,0,1,8,5,0,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step47942 : Forces 13 101 9 [2,0,1,0,5,8,0,6,0,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e610728d1883162882),(417,p 0x32992941120e60e728910830e1882),(417,p 0x194c94a088e730910830e1882)] ?_
  decide +kernel

theorem step98177 : Forces 13 101 10 [2,0,1,0,5,0,8,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step98178 : Forces 13 101 10 [2,9,1,0,5,0,8,6,0,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x1964a4a04a4e44831458a41852082902),(715,p 0x195494a04a4e44731458a41842082102),(2142,p 0x5494a4318c)] ?_
  decide +kernel

theorem step98179 : Forces 13 101 10 [2,0,1,9,5,0,8,6,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step98180 : Forces 13 101 10 [2,0,1,0,5,9,8,6,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step98181 : Forces 13 101 10 [2,0,1,0,5,0,8,6,9,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step98182 : Forces 13 101 10 [2,0,1,0,5,0,8,6,0,9,4,3] [] Required := by
  refine priced 20 [(1,p 0xc98940b49c890628d1883162882),(1,p 0xb92940949c88e628b14830e1882),(1,p 0x5494a078e628b14830e1882),(1,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step47943 : Forces 13 101 9 [2,0,1,0,5,0,8,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step98177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98178⟩, True.intro⟩, step98179⟩, True.intro⟩, step98180⟩, True.intro⟩, True.intro⟩, step98181⟩, step98182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47944 : Forces 13 101 9 [2,0,1,0,5,0,0,6,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a990628d1883162882)] ?_
  decide +kernel

theorem step47945 : Forces 13 101 9 [2,0,1,0,5,0,0,6,0,8,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step20926 : Forces 13 101 8 [2,0,1,0,5,0,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step47939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47940⟩, True.intro⟩, step47941⟩, True.intro⟩, step47942⟩, step47943⟩, True.intro⟩, step47944⟩, step47945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9378 : Forces 13 101 7 [2,0,1,0,5,0,0,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20926
  decide +kernel

theorem step47946 : Forces 13 101 9 [2,0,1,0,5,0,0,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step47947 : Forces 13 101 9 [2,8,1,0,5,0,0,0,6,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x3262926554c831468c41852082902),(278,p 0x3262924d13c731458a41842082102),(1389,p 0x1e318c)] ?_
  decide +kernel

theorem step47948 : Forces 13 101 9 [2,0,1,8,5,0,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step47949 : Forces 13 101 9 [2,0,1,0,5,8,0,0,6,0,4,3] [] Required := by
  refine priced 10002 [(429,p 0x32629265524e612728f1c831a2882),(246,p 0x32629265324e612728d1883162882),(61,p 0x3262924d320e60e728b14830e1882),(430,p 0x3262924d11ce60e728b14830e1882),(552,p 0x14a5111ce70e1882)] ?_
  decide +kernel

theorem step98183 : Forces 13 101 10 [2,0,1,0,5,0,8,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step98184 : Forces 13 101 10 [2,9,1,0,5,0,8,0,6,0,4,3] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e3c731458a41852082102),(556,p 0x64c524992838f1cc5162906),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step98185 : Forces 13 101 10 [2,0,1,9,5,0,8,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step98186 : Forces 13 101 10 [2,0,1,0,5,9,8,0,6,0,4,3] [] Required := by
  refine priced 10000 [(484,p 0x19314932520e250612828f1c831a3082),(645,p 0xc98a493250710830b14830e1882),(161,p 0x64b524990838b14830e1882),(484,p 0x529421080e1882)] ?_
  decide +kernel

theorem step98187 : Forces 13 101 10 [2,0,1,0,5,0,8,9,6,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40b51c992628f1883162882),(1,p 0xc98a48c520990628d1483162882)] ?_
  decide +kernel

theorem step98188 : Forces 13 101 10 [2,0,1,0,5,0,8,0,6,9,4,3] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step47950 : Forces 13 101 9 [2,0,1,0,5,0,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step98183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98184⟩, True.intro⟩, step98185⟩, True.intro⟩, step98186⟩, True.intro⟩, step98187⟩, True.intro⟩, step98188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47951 : Forces 13 101 9 [2,0,1,0,5,0,0,8,6,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a990628d1883162882)] ?_
  decide +kernel

theorem step47952 : Forces 13 101 9 [2,0,1,0,5,0,0,0,6,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step20927 : Forces 13 101 8 [2,0,1,0,5,0,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step47946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47947⟩, True.intro⟩, step47948⟩, True.intro⟩, step47949⟩, step47950⟩, step47951⟩, True.intro⟩, step47952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9379 : Forces 13 101 7 [2,0,1,0,5,0,0,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20927
  decide +kernel

theorem step9380 : Forces 13 101 7 [2,0,1,0,5,0,0,0,0,6,4,3] [] Required := by
  refine priced 10001 [(278,p 0x32caa890628f1883162882),(1111,p 0x329a278e628b14830e1882),(833,p 0x2a8a278c628b10830e1882),(556,p 0x89e318c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step3593 : Forces 13 101 6 [2,0,1,0,5,0,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step9373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9374⟩, True.intro⟩, step9375⟩, True.intro⟩, step9376⟩, step9377⟩, step9378⟩, step9379⟩, step9380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9381 : Forces 13 101 7 [2,0,1,0,0,5,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step9382 : Forces 13 101 7 [2,6,1,0,0,5,0,0,0,0,4,3] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step9383 : Forces 13 101 7 [2,0,1,6,0,5,0,0,0,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9384 : Forces 13 101 7 [2,0,1,0,6,5,0,0,0,0,4,3] [] Required := by
  refine priced 9999 [(500,p 0x65965524e612728f1c831a3082),(333,p 0x65965324e610728d1883162082),(667,p 0x65344f1ce60e1882)] ?_
  decide +kernel

theorem step9385 : Forces 13 101 7 [2,0,1,0,0,5,6,0,0,0,4,3] [] Required := by
  refine priced 10000 [(340,p 0x65954941c4a0c44d1883122082),(272,p 0x6594c941c4a0c3cd1883122082),(238,p 0x6594c941c420c3cd1883122082),(272,p 0x6594c941c420c3cb1483122082),(715,p 0x6554c841c420c3c910830e1882),(68,p 0x2a9a6420e34910830e1882),(34,p 0x26421018a50e1882)] ?_
  decide +kernel

theorem step9386 : Forces 13 101 7 [2,0,1,0,0,5,0,6,0,0,4,3] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step47953 : Forces 13 101 9 [2,0,1,0,0,5,0,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step47954 : Forces 13 101 9 [2,8,1,0,0,5,0,0,6,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x16a5133c73986922106)] ?_
  decide +kernel

theorem step47955 : Forces 13 101 9 [2,0,1,8,0,5,0,0,6,0,4,3] [] Required := by
  refine priced 10003 [(198,p 0x3262926592ce622414820a31a3082),(39,p 0x32629265724e61e39481ca3162882),(237,p 0x3262925d520e61e314818a3162882),(40,p 0x3262925d320e61e314818a3122082),(277,p 0x3262924d320e61e314814a3122082),(39,p 0x3262924d320e61a314814a3122082),(296,p 0x3252924d120e61a294814a3122082),(317,p 0x19294926890730d14a4122082)] ?_
  decide +kernel

theorem step98189 : Forces 13 101 10 [2,0,1,0,8,5,0,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step98190 : Forces 13 101 10 [2,9,1,0,8,5,0,0,6,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1931492a990730739468a41852082902),(1,p 0x529444739c2108),(2,p 0x294a2239ce),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step98191 : Forces 13 101 10 [2,0,1,9,8,5,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step98192 : Forces 13 101 10 [2,0,1,0,8,5,9,0,6,0,4,3] [] Required := by
  refine priced 10000 [(484,p 0x19314932520e250612828f1c831a3082),(645,p 0xc98a493250710830b14830e1882),(161,p 0x64b524990838b14830e1882),(484,p 0x529421080e1882)] ?_
  decide +kernel

theorem step98193 : Forces 13 101 10 [2,0,1,0,8,5,0,9,6,0,4,3] [] Required := by
  refine priced 10000 [(1000,p 0x19314918a41324e612728d1883162882),(111,p 0xc98a4911ce60e1882),(333,p 0x14a50f1ce60e1882)] ?_
  decide +kernel

theorem step98194 : Forces 13 101 10 [2,0,1,0,8,5,0,0,6,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step47956 : Forces 13 101 9 [2,0,1,0,8,5,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step98189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98190⟩, True.intro⟩, step98191⟩, True.intro⟩, True.intro⟩, step98192⟩, step98193⟩, True.intro⟩, step98194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47957 : Forces 13 101 9 [2,0,1,0,0,5,8,0,6,0,4,3] [] Required := by
  refine priced 10000 [(156,p 0x32629254941c4a0c44d1883122082),(938,p 0x32629254941c4a0c3cd1883122082),(156,p 0x3262924c941c4a0c3cb1483122082),(156,p 0x3262924c941c420c3c910830e1882),(469,p 0xa528421018a50e1882)] ?_
  decide +kernel

theorem step47958 : Forces 13 101 9 [2,0,1,0,0,5,0,8,6,0,4,3] [] Required := by
  refine priced 10001 [(167,p 0x32629231482649cc4cd1883162882),(500,p 0x32629231482649cc4cd1883162082),(166,p 0x32629231482649cc3cd1883162082),(334,p 0x32629229482649cc3cb1483122082),(166,p 0x294a2239cc2c910830e1882)] ?_
  decide +kernel

theorem step47959 : Forces 13 101 9 [2,0,1,0,0,5,0,0,6,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step20928 : Forces 13 101 8 [2,0,1,0,0,5,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step47953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47954⟩, True.intro⟩, step47955⟩, step47956⟩, True.intro⟩, step47957⟩, step47958⟩, True.intro⟩, step47959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9387 : Forces 13 101 7 [2,0,1,0,0,5,0,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20928
  decide +kernel

theorem step9388 : Forces 13 101 7 [2,0,1,0,0,5,0,0,0,6,4,3] [] Required := by
  refine priced 10000 [(294,p 0x32ca641cc44d1883122082),(294,p 0x32ba241cc44d1883122082),(294,p 0x32aa241cc3cd1483122082),(294,p 0x32aa241cc3cd14830e1882),(589,p 0x2a8a241cc34910830e1882),(294,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step3594 : Forces 13 101 6 [2,0,1,0,0,5,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step9381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9382⟩, True.intro⟩, step9383⟩, step9384⟩, True.intro⟩, step9385⟩, step9386⟩, step9387⟩, step9388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9389 : Forces 13 101 7 [2,0,1,0,0,0,5,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step9390 : Forces 13 101 7 [2,6,1,0,0,0,5,0,0,0,4,3] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step9391 : Forces 13 101 7 [2,0,1,6,0,0,5,0,0,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step47960 : Forces 13 101 9 [2,0,1,0,6,0,5,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step47961 : Forces 13 101 9 [2,8,1,0,6,0,5,0,0,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32ca64a0e44731458a41852082102),(1,p 0x329a6420e3c731458a41842082102),(1,p 0x55344841c318c),(4,p 0x154c8420318c),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step47962 : Forces 13 101 9 [2,0,1,8,6,0,5,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step47963 : Forces 13 101 9 [2,0,1,0,6,8,5,0,0,0,4,3] [] Required := by
  refine priced 10001 [(366,p 0x32cb2520e250612828f1c831a3082),(610,p 0x19653250710830b14830e1882),(487,p 0x19553210710830b14830e1882),(122,p 0xca6890838b14830e1882),(366,p 0x55321080e1882)] ?_
  decide +kernel

theorem step98195 : Forces 13 101 10 [2,0,1,0,6,0,5,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step98196 : Forces 13 101 10 [2,9,1,0,6,0,5,8,0,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x1964a4a04a4e44831458a41852082902),(715,p 0x195494a04a4e44731458a41842082102),(2142,p 0x5494a4318c)] ?_
  decide +kernel

theorem step98197 : Forces 13 101 10 [2,0,1,9,6,0,5,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step98198 : Forces 13 101 10 [2,0,1,0,6,9,5,8,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step98199 : Forces 13 101 10 [2,0,1,0,6,0,5,8,9,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step98200 : Forces 13 101 10 [2,0,1,0,6,0,5,8,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step47964 : Forces 13 101 9 [2,0,1,0,6,0,5,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step98195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98196⟩, True.intro⟩, step98197⟩, True.intro⟩, step98198⟩, True.intro⟩, True.intro⟩, step98199⟩, step98200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98201 : Forces 13 101 10 [2,0,1,0,6,0,5,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step98202 : Forces 13 101 10 [2,9,1,0,6,0,5,0,8,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step98203 : Forces 13 101 10 [2,0,1,9,6,0,5,0,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step98204 : Forces 13 101 10 [2,0,1,0,6,9,5,0,8,0,4,3] [] Required := by
  refine priced 10000 [(484,p 0x19314932520e250612828f1c831a3082),(645,p 0xc98a493250710830b14830e1882),(161,p 0x64b524990838b14830e1882),(484,p 0x529421080e1882)] ?_
  decide +kernel

theorem step98205 : Forces 13 101 10 [2,0,1,0,6,0,5,9,8,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step98206 : Forces 13 101 10 [2,0,1,0,6,0,5,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step47965 : Forces 13 101 9 [2,0,1,0,6,0,5,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step98201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98202⟩, True.intro⟩, step98203⟩, True.intro⟩, step98204⟩, True.intro⟩, step98205⟩, True.intro⟩, step98206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47966 : Forces 13 101 9 [2,0,1,0,6,0,5,0,0,8,4,3] [] Required := by
  refine priced 10000 [(833,p 0x194c941c78e628b14830e1882),(1667,p 0x154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step20929 : Forces 13 101 8 [2,0,1,0,6,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step47960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47961⟩, True.intro⟩, step47962⟩, True.intro⟩, step47963⟩, True.intro⟩, step47964⟩, step47965⟩, step47966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9392 : Forces 13 101 7 [2,0,1,0,6,0,5,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20929
  decide +kernel

theorem step9393 : Forces 13 101 7 [2,0,1,0,0,6,5,0,0,0,4,3] [] Required := by
  refine priced 10000 [(340,p 0x65954941c4a0c44d1883122082),(272,p 0x6594c941c4a0c3cd1883122082),(238,p 0x6594c941c420c3cd1883122082),(272,p 0x6594c941c420c3cb1483122082),(715,p 0x6554c841c420c3c910830e1882),(68,p 0x2a9a6420e34910830e1882),(34,p 0x26421018a50e1882)] ?_
  decide +kernel

theorem step9394 : Forces 13 101 7 [2,0,1,0,0,0,5,6,0,0,4,3] [] Required := by
  refine priced 10004 [(385,p 0x65931281893934cf1c83162882),(384,p 0x65525281293913cb1483122082),(385,p 0x65525281293913cb14830e1882),(769,p 0x32992940f2c910830e1882),(385,p 0x294a)] ?_
  decide +kernel

theorem step9395 : Forces 13 101 7 [2,0,1,0,0,0,5,0,6,0,4,3] [] Required := by
  refine priced 10001 [(238,p 0x64c524c9683934cf1c83162882),(119,p 0x64c524992839344d1883122082),(119,p 0x64c52499283933cb1483122082),(417,p 0x64c52499283913cb1483122082),(476,p 0x64c52499283913cb1483121882),(119,p 0x64b52499283913cb1483121882),(298,p 0x10840d14a50e1882)] ?_
  decide +kernel

theorem step9396 : Forces 13 101 7 [2,0,1,0,0,0,5,0,0,6,4,3] [] Required := by
  refine priced 10003 [(179,p 0x32c98839544f1c83162882),(357,p 0x32c98839344f1883162882),(1071,p 0x2a890838f34b10830e1882),(357,p 0x2a890838f34910830e1882)] ?_
  decide +kernel

theorem step3595 : Forces 13 101 6 [2,0,1,0,0,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step9389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9390⟩, True.intro⟩, step9391⟩, step9392⟩, step9393⟩, True.intro⟩, step9394⟩, step9395⟩, step9396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9397 : Forces 13 101 7 [2,0,1,0,0,0,0,5,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step9398 : Forces 13 101 7 [2,6,1,0,0,0,0,5,0,0,4,3] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step9399 : Forces 13 101 7 [2,0,1,6,0,0,0,5,0,0,4,3] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step47967 : Forces 13 101 9 [2,0,1,0,6,0,0,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step47968 : Forces 13 101 9 [2,8,1,0,6,0,0,5,0,0,4,3] [] Required := by
  refine priced 10000 [(909,p 0x32c98941344831468c41852082902),(455,p 0xca64a5044f18c5122106),(454,p 0x5494a489a318a),(455,p 0x252922318c),(454,p 0x39ce)] ?_
  decide +kernel

theorem step47969 : Forces 13 101 9 [2,0,1,8,6,0,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step47970 : Forces 13 101 9 [2,0,1,0,6,8,0,5,0,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e610728d1883162882),(417,p 0x32992941120e60e728910830e1882),(417,p 0x194c94a088e730910830e1882)] ?_
  decide +kernel

theorem step98207 : Forces 13 101 10 [2,0,1,0,6,0,8,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step98208 : Forces 13 101 10 [2,9,1,0,6,0,8,5,0,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x1964a4a04a4e44831458a41852082902),(715,p 0x195494a04a4e44731458a41842082102),(2142,p 0x5494a4318c)] ?_
  decide +kernel

theorem step98209 : Forces 13 101 10 [2,0,1,9,6,0,8,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step98210 : Forces 13 101 10 [2,0,1,0,6,9,8,5,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step98211 : Forces 13 101 10 [2,0,1,0,6,0,8,5,9,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40b51c992628f1883162882),(1,p 0xc98a48c520990628d1483162882)] ?_
  decide +kernel

theorem step98212 : Forces 13 101 10 [2,0,1,0,6,0,8,5,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step47971 : Forces 13 101 9 [2,0,1,0,6,0,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step98207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98208⟩, True.intro⟩, step98209⟩, True.intro⟩, step98210⟩, True.intro⟩, True.intro⟩, step98211⟩, step98212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47972 : Forces 13 101 9 [2,0,1,0,6,0,0,5,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a990628d1883162882)] ?_
  decide +kernel

theorem step47973 : Forces 13 101 9 [2,0,1,0,6,0,0,5,0,8,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step20930 : Forces 13 101 8 [2,0,1,0,6,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step47967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step47968⟩, True.intro⟩, step47969⟩, True.intro⟩, step47970⟩, step47971⟩, True.intro⟩, step47972⟩, step47973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9400 : Forces 13 101 7 [2,0,1,0,6,0,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20930
  decide +kernel

theorem step9401 : Forces 13 101 7 [2,0,1,0,0,6,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step9402 : Forces 13 101 7 [2,0,1,0,0,0,6,5,0,0,4,3] [] Required := by
  refine priced 10004 [(455,p 0x659312816939344d1883162882),(909,p 0x65525281293913cb1483121882),(454,p 0x32992940f34910830e1882)] ?_
  decide +kernel

theorem step9403 : Forces 13 101 7 [2,0,1,0,0,0,0,5,6,0,4,3] [] Required := by
  refine priced 10000 [(887,p 0x64c524629055344d1883162882),(161,p 0x64c52452904d334b1483122082),(81,p 0x4cf34910830e1882),(121,p 0x4cf18a50e1882),(81,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step9404 : Forces 13 101 7 [2,0,1,0,0,0,0,5,0,6,4,3] [] Required := by
  refine priced 9998 [(278,p 0x32625055344f1c83162882),(278,p 0x32625055344d1883122082),(277,p 0x32625055144d1883122082),(1111,p 0x4a5244d34910830e1882)] ?_
  decide +kernel

theorem step3596 : Forces 13 101 6 [2,0,1,0,0,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step9397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9398⟩, True.intro⟩, step9399⟩, step9400⟩, step9401⟩, step9402⟩, True.intro⟩, step9403⟩, step9404⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

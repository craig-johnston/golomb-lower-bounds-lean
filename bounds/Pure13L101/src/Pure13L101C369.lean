import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5525 : Forces 13 101 7 [1,0,0,0,5,0,2,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step5526 : Forces 13 101 7 [1,6,0,0,5,0,2,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step27093 : Forces 13 101 9 [1,0,6,0,5,0,2,0,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step111140 : Forces 13 101 11 [1,8,6,0,5,0,2,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111141 : Forces 13 101 11 [1,8,6,10,5,0,2,0,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111142 : Forces 13 101 11 [1,8,6,0,5,10,2,0,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step178439 : Forces 13 101 12 [1,8,6,0,5,0,2,10,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step178440 : Forces 13 101 12 [1,8,6,11,5,0,2,10,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step178441 : Forces 13 101 12 [1,8,6,0,5,11,2,10,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x32c92940949c58a41842082102),(1,p 0xcaa4a502527162906)] ?_
  decide +kernel

theorem step356209 : Forces 13 101 14 [1,8,6,0,5,0,2,10,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356210 : Forces 13 101 14 [1,8,6,13,5,0,2,10,11,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step356211 : Forces 13 101 14 [1,8,6,0,5,13,2,10,11,0,3,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step356212 : Forces 13 101 14 [1,8,6,0,5,0,2,10,11,13,3,4] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step266432 : Forces 13 101 13 [1,8,6,0,5,0,2,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step356209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356210⟩, True.intro⟩, step356211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178442 : Forces 13 101 12 [1,8,6,0,5,0,2,10,11,0,3,4] [] Required := by
  refine advance 6 8 ?_ step266432
  decide +kernel

theorem step178443 : Forces 13 101 12 [1,8,6,0,5,0,2,10,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111143 : Forces 13 101 11 [1,8,6,0,5,0,2,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step178439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178440⟩, True.intro⟩, step178441⟩, True.intro⟩, True.intro⟩, step178442⟩, step178443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178444 : Forces 13 101 12 [1,8,6,0,5,0,2,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178445 : Forces 13 101 12 [1,8,6,11,5,0,2,0,10,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step178446 : Forces 13 101 12 [1,8,6,0,5,11,2,0,10,0,3,4] [] Required := by
  refine priced 9999 [(417,p 0xc98a493250712830841478a41852082902),(416,p 0x64c524992838841878a41842082102),(2500,p 0x5a9444841c2108)] ?_
  decide +kernel

theorem step266433 : Forces 13 101 13 [1,8,6,0,5,0,2,11,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step266434 : Forces 13 101 13 [1,8,6,12,5,0,2,11,10,0,3,4] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step266435 : Forces 13 101 13 [1,8,6,0,5,12,2,11,10,0,3,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step266436 : Forces 13 101 13 [1,8,6,0,5,0,2,11,10,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step178447 : Forces 13 101 12 [1,8,6,0,5,0,2,11,10,0,3,4] [] Required := by
  refine splitGap ?_ step266433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266434⟩, True.intro⟩, step266435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178448 : Forces 13 101 12 [1,8,6,0,5,0,2,0,10,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step111144 : Forces 13 101 11 [1,8,6,0,5,0,2,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step178444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178445⟩, True.intro⟩, step178446⟩, True.intro⟩, step178447⟩, True.intro⟩, step178448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111145 : Forces 13 101 11 [1,8,6,0,5,0,2,0,0,10,3,4] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e44731458a41842082102),(1428,p 0x2689083873182108)] ?_
  decide +kernel

theorem step58717 : Forces 13 101 10 [1,8,6,0,5,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step111140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111141⟩, True.intro⟩, step111142⟩, True.intro⟩, step111143⟩, step111144⟩, step111145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27094 : Forces 13 101 9 [1,8,6,0,5,0,2,0,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step58717
  decide +kernel

theorem step27095 : Forces 13 101 9 [1,0,6,8,5,0,2,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step27096 : Forces 13 101 9 [1,0,6,0,5,8,2,0,0,0,3,4] [] Required := by
  refine priced 10002 [(417,p 0x32ca64a0e250610828f1c83162882),(416,p 0x19653250710830b10830e1882),(834,p 0x195d3250710830b10830e1882),(416,p 0xba6890838b10830e1882)] ?_
  decide +kernel

theorem step58718 : Forces 13 101 10 [1,0,6,0,5,0,2,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step58719 : Forces 13 101 10 [1,9,6,0,5,0,2,8,0,0,3,4] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step58720 : Forces 13 101 10 [1,0,6,9,5,0,2,8,0,0,3,4] [] Required := by
  refine priced 10000 [(937,p 0x1964b4a0524e448314398818c3162882),(313,p 0x65725281293911cc5162882)] ?_
  decide +kernel

theorem step58721 : Forces 13 101 10 [1,0,6,0,5,9,2,8,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step58722 : Forces 13 101 10 [1,0,6,0,5,0,2,8,9,0,3,4] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step58723 : Forces 13 101 10 [1,0,6,0,5,0,2,8,0,9,3,4] [] Required := by
  refine priced 10000 [(714,p 0xc98940c49c990628f1c83162882),(238,p 0x94a488e628b14830e1882),(477,p 0x94a4398c10840e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step27097 : Forces 13 101 9 [1,0,6,0,5,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step58718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58719⟩, True.intro⟩, step58720⟩, True.intro⟩, step58721⟩, True.intro⟩, True.intro⟩, step58722⟩, step58723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58724 : Forces 13 101 10 [1,0,6,0,5,0,2,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step178449 : Forces 13 101 12 [1,9,6,0,5,0,2,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178450 : Forces 13 101 12 [1,9,6,11,5,0,2,0,8,0,3,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step178451 : Forces 13 101 12 [1,9,6,0,5,11,2,0,8,0,3,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step178452 : Forces 13 101 12 [1,9,6,0,5,0,2,11,8,0,3,4] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step178453 : Forces 13 101 12 [1,9,6,0,5,0,2,0,8,11,3,4] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111146 : Forces 13 101 11 [1,9,6,0,5,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step178449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178450⟩, True.intro⟩, step178451⟩, True.intro⟩, step178452⟩, True.intro⟩, step178453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58725 : Forces 13 101 10 [1,9,6,0,5,0,2,0,8,0,3,4] [] Required := by
  refine advance 0 2 ?_ step111146
  decide +kernel

theorem step58726 : Forces 13 101 10 [1,0,6,9,5,0,2,0,8,0,3,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step58727 : Forces 13 101 10 [1,0,6,0,5,9,2,0,8,0,3,4] [] Required := by
  refine priced 10001 [(313,p 0x193149264a0e250610828f1483122082),(312,p 0xc98a493250710830f1483122082),(1250,p 0xc96a493250710830b14830e1882),(625,p 0xa1082)] ?_
  decide +kernel

theorem step58728 : Forces 13 101 10 [1,0,6,0,5,0,2,9,8,0,3,4] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step58729 : Forces 13 101 10 [1,0,6,0,5,0,2,0,8,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27098 : Forces 13 101 9 [1,0,6,0,5,0,2,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step58724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58725⟩, True.intro⟩, step58726⟩, True.intro⟩, step58727⟩, True.intro⟩, step58728⟩, True.intro⟩, step58729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27099 : Forces 13 101 9 [1,0,6,0,5,0,2,0,0,8,3,4] [] Required := by
  refine priced 10000 [(114,p 0x1964c41c990628f1883162882),(454,p 0x1964c41c890628f1883162882),(341,p 0x174c841c78e628b14830e1882),(682,p 0x1544841c78e628b10830e1882),(341,p 0x1344841c398c10840e1882)] ?_
  decide +kernel

theorem step12388 : Forces 13 101 8 [1,0,6,0,5,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step27093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27094⟩, True.intro⟩, step27095⟩, True.intro⟩, step27096⟩, True.intro⟩, step27097⟩, step27098⟩, step27099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5527 : Forces 13 101 7 [1,0,6,0,5,0,2,0,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12388
  decide +kernel

theorem step5528 : Forces 13 101 7 [1,0,0,6,5,0,2,0,0,0,3,4] [] Required := by
  refine priced 10004 [(426,p 0x65964c41c99062883107962882),(425,p 0x65954941c89062873105962882),(213,p 0x6594c941c88e62873105922082),(319,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step5529 : Forces 13 101 7 [1,0,0,0,5,6,2,0,0,0,3,4] [] Required := by
  refine priced 10001 [(238,p 0x65964c41c620c2d052689e3882),(417,p 0x6594c941c420c21051e68e1882),(357,p 0x1955321071638e1882),(238,p 0x1955121071638e1882),(357,p 0x194d121071638e1882),(328,p 0x25291638a1082),(505,p 0x94a438a1082)] ?_
  decide +kernel

theorem step5530 : Forces 13 101 7 [1,0,0,0,5,0,2,6,0,0,3,4] [] Required := by
  refine priced 10004 [(667,p 0x659312818939324c5226962882),(333,p 0x32992940f1cc51658e1882),(333,p 0x18a50d18c51638a1082),(1334,p 0x38a1082)] ?_
  decide +kernel

theorem step27100 : Forces 13 101 9 [1,0,0,0,5,0,2,0,6,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step111147 : Forces 13 101 11 [1,8,0,0,5,0,2,0,6,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178454 : Forces 13 101 12 [1,8,10,0,5,0,2,0,6,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178455 : Forces 13 101 12 [1,8,10,11,5,0,2,0,6,0,3,4] [] Required := by
  refine priced 10000 [(317,p 0x32629264c41c99262873103186),(477,p 0x193149264a0e4c83143988),(555,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step178456 : Forces 13 101 12 [1,8,10,0,5,11,2,0,6,0,3,4] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step178457 : Forces 13 101 12 [1,8,10,0,5,0,2,11,6,0,3,4] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step178458 : Forces 13 101 12 [1,8,10,0,5,0,2,0,6,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step111148 : Forces 13 101 11 [1,8,10,0,5,0,2,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step178454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178455⟩, True.intro⟩, step178456⟩, True.intro⟩, step178457⟩, True.intro⟩, step178458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111149 : Forces 13 101 11 [1,8,0,10,5,0,2,0,6,0,3,4] [] Required := by
  refine priced 10003 [(556,p 0x19314932620e4c831439883c518828c2),(555,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step178459 : Forces 13 101 12 [1,8,0,0,5,10,2,0,6,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356213 : Forces 13 101 14 [1,8,11,0,5,10,2,0,6,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step356214 : Forces 13 101 14 [1,8,11,13,5,10,2,0,6,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step356215 : Forces 13 101 14 [1,8,11,0,5,10,2,13,6,0,3,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step356216 : Forces 13 101 14 [1,8,11,0,5,10,2,0,6,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step266437 : Forces 13 101 13 [1,8,11,0,5,10,2,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step356213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356215⟩, True.intro⟩, step356216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178460 : Forces 13 101 12 [1,8,11,0,5,10,2,0,6,0,3,4] [] Required := by
  refine advance 5 7 ?_ step266437
  decide +kernel

theorem step178461 : Forces 13 101 12 [1,8,0,11,5,10,2,0,6,0,3,4] [] Required := by
  refine priced 9999 [(103,p 0xc98a499310718830c4144a083c718838c2),(153,p 0xc98a49931071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step178462 : Forces 13 101 12 [1,8,0,0,5,10,2,11,6,0,3,4] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step178463 : Forces 13 101 12 [1,8,0,0,5,10,2,0,6,11,3,4] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step111150 : Forces 13 101 11 [1,8,0,0,5,10,2,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step178459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178460⟩, step178461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178462⟩, True.intro⟩, step178463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111151 : Forces 13 101 11 [1,8,0,0,5,0,2,10,6,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c992628f2c518828c2),(834,p 0x1cc61218c6),(833,p 0x1218c6),(833,p 0x18c6)] ?_
  decide +kernel

theorem step111152 : Forces 13 101 11 [1,8,0,0,5,0,2,0,6,10,3,4] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step58730 : Forces 13 101 10 [1,8,0,0,5,0,2,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step111147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111148⟩, step111149⟩, True.intro⟩, step111150⟩, True.intro⟩, step111151⟩, True.intro⟩, step111152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27101 : Forces 13 101 9 [1,8,0,0,5,0,2,0,6,0,3,4] [] Required := by
  refine advance 0 2 ?_ step58730
  decide +kernel

theorem step27102 : Forces 13 101 9 [1,0,8,0,5,0,2,0,6,0,3,4] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step27103 : Forces 13 101 9 [1,0,0,8,5,0,2,0,6,0,3,4] [] Required := by
  refine priced 102 [(3,p 0x32629264c41c99262883107962882),(2,p 0x32629264c41c88e62873105962882),(7,p 0x3262924c941c88e62873105922082)] ?_
  decide +kernel

theorem step27104 : Forces 13 101 9 [1,0,0,0,5,8,2,0,6,0,3,4] [] Required := by
  refine priced 9998 [(238,p 0x32629264c41c620c31052679e3882),(952,p 0x193149264a0e21061e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step27105 : Forces 13 101 9 [1,0,0,0,5,0,2,8,6,0,3,4] [] Required := by
  refine priced 10001 [(169,p 0x326292314818a3992cc52689e3882),(594,p 0x326292314818a39324c51e5962882),(1610,p 0x38a1082)] ?_
  decide +kernel

theorem step27106 : Forces 13 101 9 [1,0,0,0,5,0,2,0,6,8,3,4] [] Required := by
  refine priced 10000 [(270,p 0xc9883911cc51e6962882),(135,p 0xb9683911cc51e5962882),(406,p 0x99283911cc51e58e1882),(135,p 0x992838f1cc51e58e1882),(1081,p 0x990838f18c51638e1882),(135,p 0x1638a1082)] ?_
  decide +kernel

theorem step12389 : Forces 13 101 8 [1,0,0,0,5,0,2,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step27100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27101⟩, step27102⟩, step27103⟩, True.intro⟩, step27104⟩, True.intro⟩, step27105⟩, True.intro⟩, step27106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5531 : Forces 13 101 7 [1,0,0,0,5,0,2,0,6,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12389
  decide +kernel

theorem step5532 : Forces 13 101 7 [1,0,0,0,5,0,2,0,0,6,3,4] [] Required := by
  refine priced 10003 [(667,p 0x32c96839120c51e5962882),(666,p 0x2e890838f1cc51648e1882),(223,p 0x2a890838f1cc51648e1882),(222,p 0x26890838f1cc51638a1082),(222,p 0x22420e18c61238a1082),(111,p 0xa1082)] ?_
  decide +kernel

theorem step2102 : Forces 13 101 6 [1,0,0,0,5,0,2,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step5525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5526⟩, step5527⟩, step5528⟩, True.intro⟩, step5529⟩, True.intro⟩, step5530⟩, step5531⟩, step5532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2103 : Forces 13 101 6 [1,0,0,0,0,5,2,0,0,0,3,4] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step2104 : Forces 13 101 6 [1,0,0,0,0,0,2,5,0,0,3,4] [] Required := by
  refine collision 6 8 10 12 7 ?_
  decide +kernel

theorem step5533 : Forces 13 101 7 [1,0,0,0,0,0,2,0,5,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step5534 : Forces 13 101 7 [1,6,0,0,0,0,2,0,5,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5535 : Forces 13 101 7 [1,0,6,0,0,0,2,0,5,0,3,4] [] Required := by
  refine priced 10000 [(303,p 0x64c524c9683934cf1c83162882),(379,p 0x64c52499283933cb1483122082),(606,p 0x64c52499283913cb1483122082),(151,p 0x64b52499283913cb10830e1882),(303,p 0xd14a50a1082),(228,p 0x14a50a1082)] ?_
  decide +kernel

theorem step5536 : Forces 13 101 7 [1,0,0,6,0,0,2,0,5,0,3,4] [] Required := by
  refine priced 10004 [(42,p 0x64c524c9883934c929079e3882),(208,p 0x64c524c9883934c82906962882),(250,p 0x64c524b9483933c72905922082),(792,p 0x64c52499283913c62905922082),(791,p 0xa1082)] ?_
  decide +kernel

theorem step27107 : Forces 13 101 9 [1,0,0,0,6,0,2,0,5,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step111153 : Forces 13 101 11 [1,8,0,0,6,0,2,0,5,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step178464 : Forces 13 101 12 [1,8,10,0,6,0,2,0,5,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178465 : Forces 13 101 12 [1,8,10,11,6,0,2,0,5,0,3,4] [] Required := by
  refine priced 10003 [(417,p 0x32629264c41c99262873103986),(833,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step178466 : Forces 13 101 12 [1,8,10,0,6,11,2,0,5,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step178467 : Forces 13 101 12 [1,8,10,0,6,0,2,11,5,0,3,4] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step178468 : Forces 13 101 12 [1,8,10,0,6,0,2,0,5,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step111154 : Forces 13 101 11 [1,8,10,0,6,0,2,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step178464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178465⟩, True.intro⟩, step178466⟩, True.intro⟩, step178467⟩, True.intro⟩, step178468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111155 : Forces 13 101 11 [1,8,0,10,6,0,2,0,5,0,3,4] [] Required := by
  refine priced 10003 [(556,p 0x19314932620e4c831439883c518828c2),(555,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step111156 : Forces 13 101 11 [1,8,0,0,6,10,2,0,5,0,3,4] [] Required := by
  refine priced 9999 [(189,p 0x193149325a0e250612828f3c518828c2),(754,p 0x193149264a0e250610828f2c418820c2),(566,p 0x64c524992838b24318818c2)] ?_
  decide +kernel

theorem step111157 : Forces 13 101 11 [1,8,0,0,6,0,2,10,5,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c992628f2c518828c2),(834,p 0x1cc61218c6),(833,p 0x1218c6),(833,p 0x18c6)] ?_
  decide +kernel

theorem step111158 : Forces 13 101 11 [1,8,0,0,6,0,2,0,5,10,3,4] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step58731 : Forces 13 101 10 [1,8,0,0,6,0,2,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step111153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111154⟩, step111155⟩, True.intro⟩, step111156⟩, True.intro⟩, step111157⟩, True.intro⟩, step111158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27108 : Forces 13 101 9 [1,8,0,0,6,0,2,0,5,0,3,4] [] Required := by
  refine advance 0 2 ?_ step58731
  decide +kernel

theorem step27109 : Forces 13 101 9 [1,0,8,0,6,0,2,0,5,0,3,4] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step27110 : Forces 13 101 9 [1,0,0,8,6,0,2,0,5,0,3,4] [] Required := by
  refine priced 102 [(3,p 0x32629264c41c99262883107962882),(2,p 0x32629264c41c88e62873105962882),(7,p 0x3262924c941c88e62873105922082)] ?_
  decide +kernel

theorem step27111 : Forces 13 101 9 [1,0,0,0,6,8,2,0,5,0,3,4] [] Required := by
  refine priced 9998 [(238,p 0x32629264c41c620c31052679e3882),(952,p 0x193149264a0e21061e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step27112 : Forces 13 101 9 [1,0,0,0,6,0,2,8,5,0,3,4] [] Required := by
  refine priced 10001 [(169,p 0x326292314818a3992cc52689e3882),(594,p 0x326292314818a39324c51e5962882),(1610,p 0x38a1082)] ?_
  decide +kernel

theorem step27113 : Forces 13 101 9 [1,0,0,0,6,0,2,0,5,8,3,4] [] Required := by
  refine priced 10000 [(270,p 0xc9883911cc51e6962882),(135,p 0xb9683911cc51e5962882),(406,p 0x99283911cc51e58e1882),(135,p 0x992838f1cc51e58e1882),(1081,p 0x990838f18c51638e1882),(135,p 0x1638a1082)] ?_
  decide +kernel

theorem step12390 : Forces 13 101 8 [1,0,0,0,6,0,2,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step27107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27108⟩, step27109⟩, step27110⟩, True.intro⟩, step27111⟩, True.intro⟩, step27112⟩, True.intro⟩, step27113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5537 : Forces 13 101 7 [1,0,0,0,6,0,2,0,5,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12390
  decide +kernel

theorem step5538 : Forces 13 101 7 [1,0,0,0,0,6,2,0,5,0,3,4] [] Required := by
  refine priced 50 [(2,p 0x64c524a92838941889e5922082),(4,p 0x64c524992838941879a4922082),(1,p 0x64c524992838841879a4922082),(1,p 0x64c524992838841879a48e1882),(2,p 0x629438a1082)] ?_
  decide +kernel

theorem step5539 : Forces 13 101 7 [1,0,0,0,0,0,2,6,5,0,3,4] [] Required := by
  refine priced 10004 [(186,p 0x64c52462903147329a67962882),(143,p 0x64c524629031472689e5962882),(414,p 0x32629231482689e5962882),(143,p 0x3262923148267965922082),(485,p 0x294a1e59248e1882)] ?_
  decide +kernel

theorem step5540 : Forces 13 101 7 [1,0,0,0,0,0,2,0,5,6,3,4] [] Required := by
  refine priced 18 [(1,p 0x1925072689e5962882),(1,p 0x1325072279a4922082),(1,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step2105 : Forces 13 101 6 [1,0,0,0,0,0,2,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step5533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5534⟩, step5535⟩, step5536⟩, step5537⟩, step5538⟩, True.intro⟩, step5539⟩, True.intro⟩, step5540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2106 : Forces 13 101 6 [1,0,0,0,0,0,2,0,0,5,3,4] [] Required := by
  refine priced 10001 [(49,p 0x6593107268a27962882),(388,p 0x65931072289e5962882),(291,p 0x65325072279e5922082),(534,p 0x5d121071e79648e1882),(146,p 0x5d121071e59648e1882),(97,p 0x4d121071e59648e1882),(825,p 0x4d121071e59238a1082)] ?_
  decide +kernel

theorem step664 : Forces 13 101 5 [1,0,0,0,0,0,2,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x65965925072689e5962882),(1,p 0x65965325072279a4922082),(1,p 0x6594d321071e69638e1882)] ?_
  decide +kernel

theorem step5541 : Forces 13 101 7 [1,4,0,0,0,0,2,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101

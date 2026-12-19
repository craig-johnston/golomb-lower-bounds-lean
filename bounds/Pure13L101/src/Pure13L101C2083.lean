import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98109 : Forces 13 101 10 [6,1,0,0,0,0,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step98110 : Forces 13 101 10 [6,1,9,0,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x3262924c941c89e68a41852082102),(624,p 0x3262924c941c89e58a41852082102),(313,p 0x3262924c941c89e58841842082102),(313,p 0x193149264a0e44f2c420c2104),(312,p 0x5a944c841c7962108),(1250,p 0x21081a294a)] ?_
  decide +kernel

theorem step98111 : Forces 13 101 10 [6,1,0,9,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x32629264a41c9a239482c518828c2),(223,p 0x32629254941c9a239482c518820c2),(111,p 0x3262924c941c89e31482c518820c2),(555,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step164144 : Forces 13 101 11 [6,1,0,0,9,0,4,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164145 : Forces 13 101 11 [6,1,10,0,9,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e44731458a41852082102),(556,p 0xc98a493250722398a2c420c2104),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step251096 : Forces 13 101 12 [6,1,0,10,9,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step251097 : Forces 13 101 12 [6,1,11,10,9,0,4,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step251098 : Forces 13 101 12 [6,1,0,10,9,11,4,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x3262924c941c420c24418818c2)] ?_
  decide +kernel

theorem step251099 : Forces 13 101 12 [6,1,0,10,9,0,4,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step251100 : Forces 13 101 12 [6,1,0,10,9,0,4,0,8,11,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step164146 : Forces 13 101 11 [6,1,0,10,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step251096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251097⟩, True.intro⟩, True.intro⟩, step251098⟩, True.intro⟩, step251099⟩, True.intro⟩, step251100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251101 : Forces 13 101 12 [6,1,0,0,9,10,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step251102 : Forces 13 101 12 [6,1,11,0,9,10,4,0,8,0,3,2] [] Required := by
  refine priced 10001 [(588,p 0xc98a493250712830841478a41852082102),(588,p 0x3262924c941c420c2c420c2104),(589,p 0x325a924c941c420c2c420c2104)] ?_
  decide +kernel

theorem step251103 : Forces 13 101 12 [6,1,0,11,9,10,4,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x3262924c941c420c24418818c2)] ?_
  decide +kernel

theorem step251104 : Forces 13 101 12 [6,1,0,0,9,10,4,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step251105 : Forces 13 101 12 [6,1,0,0,9,10,4,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step164147 : Forces 13 101 11 [6,1,0,0,9,10,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step251101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251102⟩, step251103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251104⟩, True.intro⟩, step251105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164148 : Forces 13 101 11 [6,1,0,0,9,0,4,10,8,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x19314918a40c51c992629134618828c2),(625,p 0x19314918a40c51c992628f2c518828c2),(1042,p 0x631848e18c4)] ?_
  decide +kernel

theorem step164149 : Forces 13 101 11 [6,1,0,0,9,0,4,0,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step98112 : Forces 13 101 10 [6,1,0,0,9,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step164144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164145⟩, step164146⟩, True.intro⟩, step164147⟩, True.intro⟩, step164148⟩, True.intro⟩, step164149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98113 : Forces 13 101 10 [6,1,0,0,0,9,4,0,8,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x32629254941c4a0c44f2c518820c2),(555,p 0x3262924c941c420c3cd24418818c2),(556,p 0x325a924c941c420c3cb24418818c2)] ?_
  decide +kernel

theorem step98114 : Forces 13 101 10 [6,1,0,0,0,0,4,9,8,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x326292314818a3934cf2c518828c2),(769,p 0xa52879648e18c4),(770,p 0x69648e18c4)] ?_
  decide +kernel

theorem step98115 : Forces 13 101 10 [6,1,0,0,0,0,4,0,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47914 : Forces 13 101 9 [6,1,0,0,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step98109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98110⟩, step98111⟩, step98112⟩, step98113⟩, True.intro⟩, step98114⟩, True.intro⟩, step98115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47915 : Forces 13 101 9 [6,1,0,0,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x3299283913cb24418818c2),(1428,p 0x1344841c79648e18c4),(2857,p 0x162108)] ?_
  decide +kernel

theorem step9316 : Forces 13 101 7 [0,1,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2c92839344d18830a410b),(555,p 0xcb299283913cb1483084109),(556,p 0x6534c841c79e4884187),(3333,p 0x3)] ?_
  decide +kernel

theorem step9317 : Forces 13 101 7 [0,1,0,6,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(196,p 0xcb2c98839344829058a310b),(478,p 0xcb2a92839144729058a3109),(674,p 0xcb299283913c62904883109),(65,p 0xca6890838f2c52904883107),(22,p 0xc528890838f2c52903863105),(369,p 0x108405)] ?_
  decide +kernel

theorem step9318 : Forces 13 101 7 [0,1,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(109,p 0xcb2c98839324c52278e310b),(217,p 0xcb2c96839320c51e58a310b),(109,p 0xcb2a92839120c51e58a3109),(326,p 0xcb2a92839120c51a58a3109),(109,p 0xcb2992839120c51a58a3109),(326,p 0xcb299283911cc5164883107),(217,p 0xca6890838f1cc5163863107)] ?_
  decide +kernel

theorem step9319 : Forces 13 101 7 [0,1,0,0,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(15,p 0xcb2c98838c418ca6890310f),(138,p 0xcb2c98838c418aa6890310f),(16,p 0xcb2c98838c418aa258a3109),(966,p 0xcb2992838841879a4883109),(491,p 0x6534c841c6963863107)] ?_
  decide +kernel

theorem step9320 : Forces 13 101 7 [0,1,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0xcb262503127269a268c310b),(257,p 0xcb2625031272689e58a310b),(513,p 0xca64a502527226964883107),(769,p 0x65325281e6963863107)] ?_
  decide +kernel

theorem step9321 : Forces 13 101 7 [0,1,0,0,0,0,4,0,6,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0xc98a49929072699e68c310b),(217,p 0xc98a49525072679a58a3109),(218,p 0xc98a49525072679a4883109),(434,p 0xc98a49325071e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step9322 : Forces 13 101 7 [0,1,0,0,0,0,4,0,0,6,3,2] [] Required := by
  refine priced 10000 [(588,p 0x65929072289e58a3109),(588,p 0x5d521072279a4883109),(589,p 0x55121071e6963863107),(3529,p 0x3)] ?_
  decide +kernel

end Pure13L101

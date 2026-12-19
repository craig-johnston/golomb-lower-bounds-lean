import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8921 : Forces 13 101 7 [2,1,0,0,5,0,0,0,0,0,4,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca6990628f2c518828c2),(1,p 0x64c62ccb29a688e628d24418820c2),(1,p 0x64c62cca69a278c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step8922 : Forces 13 101 7 [2,1,6,0,5,0,0,0,0,0,4,0] [] Required := by
  refine priced 10000 [(294,p 0x3263166596554c931478c41852082902),(294,p 0x3263166595d344831478a41852082902),(294,p 0x3263166595d344831468a41852082902),(589,p 0x3263166554d13c73142908),(3823,p 0x6318)] ?_
  decide +kernel

theorem step8923 : Forces 13 101 7 [2,1,0,6,5,0,0,0,0,0,4,0] [] Required := by
  refine priced 10000 [(294,p 0x3263166596554c9314398834518828c2),(294,p 0x3263166595d344831439882c518828c2),(294,p 0x3263166595d344831431882c518828c2),(589,p 0x19318b32aa689e398a1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step8924 : Forces 13 101 7 [2,1,0,0,5,6,0,0,0,0,4,0] [] Required := by
  refine priced 10000 [(294,p 0x32631665965524e612728f34518828c2),(294,p 0x3263166595d320e610728f2c518828c2),(294,p 0x3263166595d320e610728d2c518828c2),(589,p 0x3263166554d11ce60e728b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step8925 : Forces 13 101 7 [2,1,0,0,5,0,6,0,0,0,4,0] [] Required := by
  refine priced 10000 [(294,p 0x32631665964a41c992628f34518828c2),(294,p 0x3263166595c941c890628f2c518828c2),(294,p 0x3263166595c941c890628d2c518828c2),(589,p 0x3263166554c841c78e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step8926 : Forces 13 101 7 [2,1,0,0,5,0,0,6,0,0,4,0] [] Required := by
  refine priced 10000 [(833,p 0x326316659312826990628f2c518828c2),(834,p 0x32631665325282278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step8927 : Forces 13 101 7 [2,1,0,0,5,0,0,0,6,0,4,0] [] Required := by
  refine priced 10000 [(294,p 0x32631664c524caa992628f34518828c2),(294,p 0x32631664c524ba6890628f2c518828c2),(294,p 0x32631664c524ba6890628d2c518828c2),(589,p 0x32631664a5249a278e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step8928 : Forces 13 101 7 [2,1,0,0,5,0,0,0,0,6,4,0] [] Required := by
  refine priced 10002 [(75,p 0x326316318a32caa990628f34518828c2),(298,p 0x326316318a32caa990628f2c518828c2),(75,p 0x326316318a32ca6990628f2c518828c2),(74,p 0x326316318a32ca6890628f2c518828c2),(299,p 0x326316318a32ca6890628d2c518828c2),(75,p 0x326316318a32aa2890628d2c518818c2),(149,p 0x326316318a2a9a278e628d1c318818c2),(373,p 0x326316318a2a8a278e628b1c318818c2),(149,p 0x326316318a2689e78c628b1c318818c2),(75,p 0xc98c58c62839ce),(3358,p 0x6318)] ?_
  decide +kernel

theorem step19608 : Forces 13 101 8 [2,1,0,0,5,0,0,0,0,0,4,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19609 : Forces 13 101 8 [2,1,7,0,5,0,0,0,0,0,4,6] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step19610 : Forces 13 101 8 [2,1,0,7,5,0,0,0,0,0,4,6] [] Required := by
  refine priced 10000 [(741,p 0x6596534c831439882c518828c2),(370,p 0x65955344731439882c518828c2),(370,p 0x2d4a2279a318a)] ?_
  decide +kernel

theorem step19611 : Forces 13 101 8 [2,1,0,0,5,7,0,0,0,0,4,6] [] Required := by
  refine priced 10000 [(152,p 0x65965724e612729134618830c2),(151,p 0x65965524e612728f34618830c2),(303,p 0x65965524e610728f34618830c2),(152,p 0x6574d11ce60e728d1c318818c2),(454,p 0x6554d11ce60e728b1c318818c2),(303,p 0x32aa688e730b1c318818c2)] ?_
  decide +kernel

theorem step43863 : Forces 13 101 9 [2,1,0,0,5,0,7,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step43864 : Forces 13 101 9 [2,1,8,0,5,0,7,0,0,0,4,6] [] Required := by
  refine priced 10001 [(556,p 0x32caa520e44831478a41852082902),(555,p 0x32ba64a0e44731458a41852082902),(2778,p 0x154c8420318c)] ?_
  decide +kernel

theorem step43865 : Forces 13 101 9 [2,1,0,8,5,0,7,0,0,0,4,6] [] Required := by
  refine priced 10002 [(175,p 0x32cb2520e4c8314418834618830c2),(527,p 0x32cb24a0e4c831439882c518828c2),(175,p 0x32cae4a0e4c831439882c518828c2),(176,p 0x32caa4a0e44731439882c518828c2),(175,p 0xa528318c)] ?_
  decide +kernel

theorem step43866 : Forces 13 101 9 [2,1,0,0,5,8,7,0,0,0,4,6] [] Required := by
  refine priced 33 [(1,p 0x32cb2620e29061282913c718838c2),(1,p 0x32caa4a0e250610828f2c518828c2),(3,p 0xcaa990838b1c318818c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step43867 : Forces 13 101 9 [2,1,0,0,5,0,7,8,0,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c990628f2c518828c2),(834,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91002 : Forces 13 101 10 [2,1,0,0,5,0,7,0,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91003 : Forces 13 101 10 [2,1,9,0,5,0,7,0,8,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91004 : Forces 13 101 10 [2,1,0,9,5,0,7,0,8,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x1931492e520e4c831439882c518828c2),(666,p 0x193149264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step91005 : Forces 13 101 10 [2,1,0,0,5,9,7,0,8,0,4,6] [] Required := by
  refine priced 10003 [(667,p 0x19314932520e250612828f34618830c2),(666,p 0x64b524990838b1c318818c2)] ?_
  decide +kernel

theorem step91006 : Forces 13 101 10 [2,1,0,0,5,0,7,9,8,0,4,6] [] Required := by
  refine priced 10002 [(103,p 0x19314918a40c51cb9462913c718838c2),(516,p 0x19314918a40b51c992628f2c518828c2),(309,p 0xc98a48c520990628f2c518828c2)] ?_
  decide +kernel

theorem step91007 : Forces 13 101 10 [2,1,0,0,5,0,7,0,8,9,4,6] [] Required := by
  refine priced 10001 [(417,p 0x5ca41c990628f2c518828c2),(416,p 0x5ca41c88e628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step43868 : Forces 13 101 9 [2,1,0,0,5,0,7,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step91002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91003⟩, step91004⟩, True.intro⟩, step91005⟩, True.intro⟩, step91006⟩, True.intro⟩, step91007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43869 : Forces 13 101 9 [2,1,0,0,5,0,7,0,0,8,4,6] [] Required := by
  refine priced 10004 [(152,p 0x1964b41c990628f2c518828c2),(606,p 0x195ca41c890628f2c518828c2),(303,p 0x174c841c78e628b1c318818c2),(757,p 0x1544841c78c628b1c318818c2),(303,p 0x1084063182108)] ?_
  decide +kernel

theorem step19612 : Forces 13 101 8 [2,1,0,0,5,0,7,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step43863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43864⟩, step43865⟩, True.intro⟩, step43866⟩, True.intro⟩, step43867⟩, step43868⟩, step43869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43870 : Forces 13 101 9 [2,1,0,0,5,0,0,7,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step43871 : Forces 13 101 9 [2,1,8,0,5,0,0,7,0,0,4,6] [] Required := by
  refine priced 10000 [(741,p 0x32c98941344831468a41852082902),(370,p 0x32b94941344831468a41852082902),(1111,p 0x5494a479a318a)] ?_
  decide +kernel

theorem step43872 : Forces 13 101 9 [2,1,0,8,5,0,0,7,0,0,4,6] [] Required := by
  refine priced 147 [(4,p 0x32c9894154c8314418834618830c2),(10,p 0x32c9894134c831439882c518828c2),(1,p 0x32a92941144631431882c518828c2)] ?_
  decide +kernel

theorem step43873 : Forces 13 101 9 [2,1,0,0,5,8,0,7,0,0,4,6] [] Required := by
  refine priced 10002 [(444,p 0x32c98941724e612729134618830c2),(223,p 0x32c96941320e610728d2c518828c2),(666,p 0x195494a088e730b1c318818c2),(223,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step43874 : Forces 13 101 9 [2,1,0,0,5,0,8,7,0,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c990628f2c518828c2),(834,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step43875 : Forces 13 101 9 [2,1,0,0,5,0,0,7,8,0,4,6] [] Required := by
  refine priced 10000 [(556,p 0x32629231482a992628d2c518828c2),(555,p 0x3262922d4826990628d2c518828c2)] ?_
  decide +kernel

theorem step43876 : Forces 13 101 9 [2,1,0,0,5,0,0,7,0,8,4,6] [] Required := by
  refine priced 10002 [(185,p 0x1931282e992629134618830c2),(185,p 0x1931282a990628f2c518828c2),(371,p 0x19312826890628f2c518828c2),(370,p 0x1525282278c628b1c318818c2),(556,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step19613 : Forces 13 101 8 [2,1,0,0,5,0,0,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step43870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43871⟩, step43872⟩, True.intro⟩, step43873⟩, step43874⟩, True.intro⟩, step43875⟩, step43876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43877 : Forces 13 101 9 [2,1,0,0,5,0,0,0,7,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step43878 : Forces 13 101 9 [2,1,8,0,5,0,0,0,7,0,4,6] [] Required := by
  refine priced 9998 [(256,p 0x3262926554c931478c41862083102),(513,p 0x3262925d34c831468a41852082902),(513,p 0x1931492699e398a2c420c2104),(256,p 0x294a2279a318a)] ?_
  decide +kernel

theorem step43879 : Forces 13 101 9 [2,1,0,8,5,0,0,0,7,0,4,6] [] Required := by
  refine priced 9999 [(952,p 0x3262926534c831439882c518828c2),(159,p 0x3262924d13c731439882c518828c2),(238,p 0xb52879a318a)] ?_
  decide +kernel

theorem step43880 : Forces 13 101 9 [2,1,0,0,5,8,0,0,7,0,4,6] [] Required := by
  refine priced 10003 [(667,p 0x32629265524e612728f34618830c2),(666,p 0x325a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step91008 : Forces 13 101 10 [2,1,0,0,5,0,8,0,7,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91009 : Forces 13 101 10 [2,1,9,0,5,0,8,0,7,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91010 : Forces 13 101 10 [2,1,0,9,5,0,8,0,7,0,4,6] [] Required := by
  refine priced 10000 [(667,p 0x1931492e520e4c831439882c518828c2),(666,p 0x193149264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step91011 : Forces 13 101 10 [2,1,0,0,5,9,8,0,7,0,4,6] [] Required := by
  refine priced 10003 [(667,p 0x19314932520e250612828f34618830c2),(666,p 0x64b524990838b1c318818c2)] ?_
  decide +kernel

theorem step91012 : Forces 13 101 10 [2,1,0,0,5,0,8,9,7,0,4,6] [] Required := by
  refine priced 10002 [(103,p 0x19314918a40c51cb9462913c718838c2),(516,p 0x19314918a40b51c992628f2c518828c2),(309,p 0xc98a48c520990628f2c518828c2)] ?_
  decide +kernel

theorem step91013 : Forces 13 101 10 [2,1,0,0,5,0,8,0,7,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step43881 : Forces 13 101 9 [2,1,0,0,5,0,8,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step91008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91009⟩, step91010⟩, True.intro⟩, step91011⟩, True.intro⟩, step91012⟩, True.intro⟩, step91013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43882 : Forces 13 101 9 [2,1,0,0,5,0,0,8,7,0,4,6] [] Required := by
  refine priced 10000 [(556,p 0x32629231482a992628d2c518828c2),(555,p 0x3262922d4826990628d2c518828c2)] ?_
  decide +kernel

theorem step43883 : Forces 13 101 9 [2,1,0,0,5,0,0,0,7,8,4,6] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19614 : Forces 13 101 8 [2,1,0,0,5,0,0,0,7,0,4,6] [] Required := by
  refine splitGap ?_ step43877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43878⟩, step43879⟩, True.intro⟩, step43880⟩, step43881⟩, step43882⟩, True.intro⟩, step43883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19615 : Forces 13 101 8 [2,1,0,0,5,0,0,0,0,7,4,6] [] Required := by
  refine priced 10000 [(417,p 0x32caa890628f2c518828c2),(416,p 0x32ba6890628f2c518828c2),(417,p 0x2e9a278e628b1c318818c2),(417,p 0x2a8a278c628b1c318818c2),(416,p 0x8420318c)] ?_
  decide +kernel

theorem step8929 : Forces 13 101 7 [2,1,0,0,5,0,0,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step19608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19609⟩, step19610⟩, True.intro⟩, step19611⟩, step19612⟩, step19613⟩, step19614⟩, step19615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3389 : Forces 13 101 6 [2,1,0,0,5,0,0,0,0,0,4,0] [] Required := by
  refine splitGap ?_ step8921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8922⟩, step8923⟩, True.intro⟩, step8924⟩, step8925⟩, step8926⟩, step8927⟩, step8928⟩, True.intro⟩, step8929⟩
  decide +kernel

end Pure13L101

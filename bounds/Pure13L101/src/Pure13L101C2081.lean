import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98074 : Forces 13 101 10 [6,1,0,0,0,4,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step98075 : Forces 13 101 10 [6,1,9,0,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x32629265324e62278c41862082902),(3,p 0x3262924d320e61e68841842082102),(3,p 0x5a944cf1ce61a2108),(2,p 0x4210)] ?_
  decide +kernel

theorem step98076 : Forces 13 101 10 [6,1,0,9,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(54,p 0x32629265930e626414834618830c2),(484,p 0x32629265324e622394834618820c2),(107,p 0x32629265324e61e394824418820c2),(645,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step164072 : Forces 13 101 11 [6,1,0,0,9,4,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step164073 : Forces 13 101 11 [6,1,10,0,9,4,0,0,8,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x19314932992730839468c41862082902),(715,p 0x18a5113c73982108),(714,p 0x14a5113c73982108),(714,p 0x529444739c2108),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step164074 : Forces 13 101 11 [6,1,0,10,9,4,0,0,8,0,3,2] [] Required := by
  refine priced 9999 [(323,p 0x19314932a92730939441c834618828c2),(322,p 0x19314932992730839439c834618820c2),(645,p 0xc98a49344839839ca24418818c2)] ?_
  decide +kernel

theorem step250994 : Forces 13 101 12 [6,1,0,0,9,4,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250995 : Forces 13 101 12 [6,1,11,0,9,4,10,0,8,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x16a5084202108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step250996 : Forces 13 101 12 [6,1,0,11,9,4,10,0,8,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x64c524c9283894184a0a34618828c2),(953,p 0x3262924c841c420c24418818c2),(952,p 0x4210)] ?_
  decide +kernel

theorem step347790 : Forces 13 101 13 [6,1,0,0,9,4,10,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step347791 : Forces 13 101 13 [6,1,12,0,9,4,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step347792 : Forces 13 101 13 [6,1,0,12,9,4,10,11,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step347793 : Forces 13 101 13 [6,1,0,0,9,4,10,11,8,12,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step250997 : Forces 13 101 12 [6,1,0,0,9,4,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step347790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347791⟩, step347792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250998 : Forces 13 101 12 [6,1,0,0,9,4,10,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step164075 : Forces 13 101 11 [6,1,0,0,9,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step250994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250995⟩, step250996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250997⟩, True.intro⟩, step250998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250999 : Forces 13 101 12 [6,1,0,0,9,4,0,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step251000 : Forces 13 101 12 [6,1,11,0,9,4,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step251001 : Forces 13 101 12 [6,1,0,11,9,4,0,10,8,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step347794 : Forces 13 101 13 [6,1,0,0,9,4,11,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step347795 : Forces 13 101 13 [6,1,12,0,9,4,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step347796 : Forces 13 101 13 [6,1,0,12,9,4,11,10,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step347797 : Forces 13 101 13 [6,1,0,0,9,4,11,10,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step251002 : Forces 13 101 12 [6,1,0,0,9,4,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step347794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347795⟩, step347796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251003 : Forces 13 101 12 [6,1,0,0,9,4,0,10,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step164076 : Forces 13 101 11 [6,1,0,0,9,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step250999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251000⟩, step251001⟩, True.intro⟩, True.intro⟩, step251002⟩, True.intro⟩, True.intro⟩, step251003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164077 : Forces 13 101 11 [6,1,0,0,9,4,0,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step98077 : Forces 13 101 10 [6,1,0,0,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step164072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164073⟩, step164074⟩, True.intro⟩, True.intro⟩, step164075⟩, step164076⟩, True.intro⟩, step164077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98078 : Forces 13 101 10 [6,1,0,0,0,4,9,0,8,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x32629264941c4a0c4cf34618828c2),(445,p 0x3262924c941c4a0c3cd24418820c2),(222,p 0x3262924c941c4a0c3cd24418818c2),(667,p 0x3262924c941c420c3cd24418818c2),(222,p 0x21081a48e18c4)] ?_
  decide +kernel

theorem step164078 : Forces 13 101 11 [6,1,0,0,0,4,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step164079 : Forces 13 101 11 [6,1,10,0,0,4,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step164080 : Forces 13 101 11 [6,1,0,10,0,4,0,9,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step251004 : Forces 13 101 12 [6,1,0,0,10,4,0,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step251005 : Forces 13 101 12 [6,1,11,0,10,4,0,9,8,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520992730939478c41862082902),(833,p 0xc98a48c520992730839468a41852082102),(556,p 0x39ce)] ?_
  decide +kernel

theorem step251006 : Forces 13 101 12 [6,1,0,11,10,4,0,9,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step251007 : Forces 13 101 12 [6,1,0,0,10,4,11,9,8,0,3,2] [] Required := by
  refine priced 10003 [(656,p 0x19314918a40f34618820c2),(492,p 0x19314914a40d24418818c2),(327,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step251008 : Forces 13 101 12 [6,1,0,0,10,4,0,9,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step164081 : Forces 13 101 11 [6,1,0,0,10,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step251004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251005⟩, step251006⟩, True.intro⟩, True.intro⟩, step251007⟩, True.intro⟩, True.intro⟩, step251008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164082 : Forces 13 101 11 [6,1,0,0,0,4,10,9,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32629244d24418820c2)] ?_
  decide +kernel

theorem step164083 : Forces 13 101 11 [6,1,0,0,0,4,0,9,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step98079 : Forces 13 101 10 [6,1,0,0,0,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step164078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164079⟩, step164080⟩, step164081⟩, True.intro⟩, step164082⟩, True.intro⟩, True.intro⟩, step164083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98080 : Forces 13 101 10 [6,1,0,0,0,4,0,0,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47906 : Forces 13 101 9 [6,1,0,0,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step98074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98075⟩, step98076⟩, step98077⟩, True.intro⟩, step98078⟩, step98079⟩, True.intro⟩, step98080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47907 : Forces 13 101 9 [6,1,0,0,0,4,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x32aa241cc3cd24418818c2),(1428,p 0x1344f1ce61a48e18c4)] ?_
  decide +kernel

theorem step9307 : Forces 13 101 7 [0,1,6,0,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2ca649cc44d18830a410b),(555,p 0xcb29a641cc3cb1483084109),(556,p 0x6534d11ce61e4884187),(3333,p 0x3)] ?_
  decide +kernel

theorem step9308 : Forces 13 101 7 [0,1,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0xcb2cae59cc44829068c310d),(209,p 0xcb2ca649cc44829068c310d),(833,p 0xcb29a641cc3c62904883109),(139,p 0x314a108405),(278,p 0x108405),(3333,p 0x3)] ?_
  decide +kernel

theorem step9309 : Forces 13 101 7 [0,1,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2ca649cc24e51e68c310b),(715,p 0xcaa9a239cc1ce5163863107)] ?_
  decide +kernel

theorem step9310 : Forces 13 101 7 [0,1,0,0,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10003 [(15,p 0xcb2c98838c418ca6890310f),(138,p 0xcb2c98838c418aa6890310f),(16,p 0xcb2c98838c418aa258a3109),(966,p 0xcb2992838841879a4883109),(491,p 0x6534c841c6963863107)] ?_
  decide +kernel

theorem step9311 : Forces 13 101 7 [0,1,0,0,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(586,p 0xcb262504c939889e68c3109),(293,p 0xcb262504c939889a4883109),(125,p 0xcaa4a5044839879a4883107),(84,p 0xcaa4a5044839869a4883107),(167,p 0xca64a504483986924883107),(251,p 0x324a524473986923863105)] ?_
  decide +kernel

theorem step9312 : Forces 13 101 7 [0,1,0,0,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0xc98a4994c939899e68c3109),(147,p 0xc98a4994c939879a4883109),(687,p 0xc98a4934c839879a4883109),(49,p 0xc98a4933c739879a3863107),(147,p 0x1529492678e73062943863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step9313 : Forces 13 101 7 [0,1,0,0,0,4,0,0,0,6,3,2] [] Required := by
  refine priced 10000 [(588,p 0x65954839889e58a3109),(588,p 0x5d544839879a4883109),(589,p 0x5514473986963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step9314 : Forces 13 101 7 [0,1,0,0,0,0,4,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x1965925072689e58a310b),(1,p 0x1965325072279a4883109),(1,p 0x194d321071e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step47908 : Forces 13 101 9 [6,1,0,0,0,0,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47909 : Forces 13 101 9 [6,1,8,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(294,p 0x6594c941c8a278a41852082902),(1177,p 0x6594c941c89e58841842082102),(588,p 0x5d344841c7962108),(588,p 0x1344841c6962108)] ?_
  decide +kernel

theorem step98081 : Forces 13 101 10 [6,1,0,8,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step98082 : Forces 13 101 10 [6,1,9,8,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step164084 : Forces 13 101 11 [6,1,0,8,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step164085 : Forces 13 101 11 [6,1,10,8,9,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step164086 : Forces 13 101 11 [6,1,0,8,9,10,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xcb29928388418420a24418820c2)] ?_
  decide +kernel

theorem step251009 : Forces 13 101 12 [6,1,0,8,9,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step251010 : Forces 13 101 12 [6,1,11,8,9,0,4,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step251011 : Forces 13 101 12 [6,1,0,8,9,11,4,10,0,0,3,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251012 : Forces 13 101 12 [6,1,0,8,9,0,4,10,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251013 : Forces 13 101 12 [6,1,0,8,9,0,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step164087 : Forces 13 101 11 [6,1,0,8,9,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step251009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251010⟩, True.intro⟩, True.intro⟩, step251011⟩, True.intro⟩, True.intro⟩, step251012⟩, step251013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164088 : Forces 13 101 11 [6,1,0,8,9,0,4,0,10,0,3,2] [] Required := by
  refine priced 196 [(2,p 0x19314932620e4c9314418834618828c2),(8,p 0x193149325a0e4c831439882c518828c2),(9,p 0x193149264a0e44731439882c518820c2),(5,p 0x193149264a0e447314398824418820c2)] ?_
  decide +kernel

theorem step251014 : Forces 13 101 12 [6,1,0,8,9,0,4,0,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step251015 : Forces 13 101 12 [6,1,11,8,9,0,4,0,0,10,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step251016 : Forces 13 101 12 [6,1,0,8,9,11,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step251017 : Forces 13 101 12 [6,1,0,8,9,0,4,11,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step251018 : Forces 13 101 12 [6,1,0,8,9,0,4,0,11,10,3,2] [] Required := by
  refine priced 5000 [(55,p 0x32620e4c831439882c518828c2),(55,p 0x32620e4c831439882c518820c2),(55,p 0x325a0e44731439882c518820c2),(604,p 0x264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step164089 : Forces 13 101 11 [6,1,0,8,9,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step251014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251015⟩, True.intro⟩, True.intro⟩, step251016⟩, True.intro⟩, step251017⟩, step251018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98083 : Forces 13 101 10 [6,1,0,8,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step164084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164085⟩, True.intro⟩, True.intro⟩, step164086⟩, True.intro⟩, step164087⟩, step164088⟩, step164089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164090 : Forces 13 101 11 [6,1,0,8,0,9,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164091 : Forces 13 101 11 [6,1,10,8,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step164092 : Forces 13 101 11 [6,1,0,8,10,9,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step251019 : Forces 13 101 12 [6,1,0,8,0,9,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251020 : Forces 13 101 12 [6,1,11,8,0,9,4,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step251021 : Forces 13 101 12 [6,1,0,8,11,9,4,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e24418820c2)] ?_
  decide +kernel

theorem step251022 : Forces 13 101 12 [6,1,0,8,0,9,4,10,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x19314922394824418820c2),(834,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step251023 : Forces 13 101 12 [6,1,0,8,0,9,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step164093 : Forces 13 101 11 [6,1,0,8,0,9,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step251019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251020⟩, True.intro⟩, step251021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251022⟩, step251023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164094 : Forces 13 101 11 [6,1,0,8,0,9,4,0,10,0,3,2] [] Required := by
  refine priced 9998 [(120,p 0x19314932620e31062a49483c718838c2),(121,p 0x19314932620e29062649483c718830c2),(1084,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step164095 : Forces 13 101 11 [6,1,0,8,0,9,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step98084 : Forces 13 101 10 [6,1,0,8,0,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step164090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164091⟩, True.intro⟩, step164092⟩, True.intro⟩, True.intro⟩, step164093⟩, step164094⟩, step164095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164096 : Forces 13 101 11 [6,1,0,8,0,0,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164097 : Forces 13 101 11 [6,1,10,8,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step251024 : Forces 13 101 12 [6,1,0,8,10,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step251025 : Forces 13 101 12 [6,1,11,8,10,0,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step347798 : Forces 13 101 13 [6,1,0,8,10,11,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step347799 : Forces 13 101 13 [6,1,12,8,10,11,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step347800 : Forces 13 101 13 [6,1,0,8,10,11,4,9,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step347801 : Forces 13 101 13 [6,1,0,8,10,11,4,9,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step251026 : Forces 13 101 12 [6,1,0,8,10,11,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step347798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347800⟩, step347801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251027 : Forces 13 101 12 [6,1,0,8,10,0,4,9,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251028 : Forces 13 101 12 [6,1,0,8,10,0,4,9,0,11,3,2] [] Required := by
  refine priced 10003 [(333,p 0x64c4a0624e4c8314418834618828c2),(334,p 0x64c4a0624e44831439882c518828c2),(1666,p 0x4a521cc60e18c4)] ?_
  decide +kernel

theorem step164098 : Forces 13 101 11 [6,1,0,8,10,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step251024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251025⟩, True.intro⟩, True.intro⟩, step251026⟩, True.intro⟩, True.intro⟩, step251027⟩, step251028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251029 : Forces 13 101 12 [6,1,0,8,0,10,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251030 : Forces 13 101 12 [6,1,11,8,0,10,4,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step347802 : Forces 13 101 13 [6,1,0,8,11,10,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step347803 : Forces 13 101 13 [6,1,12,8,11,10,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step347804 : Forces 13 101 13 [6,1,0,8,11,10,4,9,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step347805 : Forces 13 101 13 [6,1,0,8,11,10,4,9,0,12,3,2] [] Required := by
  refine priced 2 [(1,p 0x25290e18c4),(1,p 0x4a52)] ?_
  decide +kernel

theorem step251031 : Forces 13 101 12 [6,1,0,8,11,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step347802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347804⟩, step347805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347806 : Forces 13 101 13 [6,1,0,8,0,10,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347807 : Forces 13 101 13 [6,1,12,8,0,10,4,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step347808 : Forces 13 101 13 [6,1,0,8,12,10,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step347809 : Forces 13 101 13 [6,1,0,8,0,10,4,9,11,12,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step251032 : Forces 13 101 12 [6,1,0,8,0,10,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step347806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347807⟩, True.intro⟩, step347808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251033 : Forces 13 101 12 [6,1,0,8,0,10,4,9,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step164099 : Forces 13 101 11 [6,1,0,8,0,10,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step251029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251030⟩, True.intro⟩, step251031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251032⟩, step251033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164100 : Forces 13 101 11 [6,1,0,8,0,0,4,9,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x19314918a40a51c9a239482c518828c2),(417,p 0x64a52489e294824418820c2)] ?_
  decide +kernel

theorem step164101 : Forces 13 101 11 [6,1,0,8,0,0,4,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step98085 : Forces 13 101 10 [6,1,0,8,0,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step164096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164097⟩, True.intro⟩, step164098⟩, step164099⟩, True.intro⟩, True.intro⟩, step164100⟩, step164101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98086 : Forces 13 101 10 [6,1,0,8,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x32629264a41c9a239482c518828c2),(223,p 0x32629254941c9a239482c518820c2),(111,p 0x3262924c941c89e31482c518820c2),(555,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step98087 : Forces 13 101 10 [6,1,0,8,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 10001 [(156,p 0x1964c41c9a241482c518828c2),(157,p 0x1964a41c8a239482c518828c2),(937,p 0x194c941c89e314824418820c2),(781,p 0x9a2420e3cb14a40e18c4)] ?_
  decide +kernel

theorem step47910 : Forces 13 101 9 [6,1,0,8,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step98081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98082⟩, True.intro⟩, step98083⟩, step98084⟩, True.intro⟩, step98085⟩, step98086⟩, step98087⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

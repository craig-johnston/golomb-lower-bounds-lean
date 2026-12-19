import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18418 : Forces 13 101 8 [1,5,4,0,0,0,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a278a41852082902),(1,p 0x19316a329a689e68841842082102),(1,p 0x19316a269a279a2908)] ?_
  decide +kernel

theorem step18419 : Forces 13 101 8 [1,5,4,7,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0xc98b51965755320a41051862883142),(104,p 0xc98b5196575531ca40e51862883142),(48,p 0xc98b5196575511ca40e51862883142),(19,p 0xc98b5196574511ca40e51852882942),(200,p 0xc98b51965745118a40c51852882942),(200,p 0xc98b51965545118a40c51852882942),(19,p 0xc98b5195d545118a40c51852882942),(19,p 0xc98b5195d144f18a40a51852882942),(57,p 0x3262d46574513c52902946),(38,p 0x3262d46554513c52902946),(19,p 0x3262d45554513452902946),(915,p 0x64c5a8aa289e314a)] ?_
  decide +kernel

theorem step40943 : Forces 13 101 9 [1,5,4,0,7,0,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step40944 : Forces 13 101 9 [1,5,4,8,7,0,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step40945 : Forces 13 101 9 [1,5,4,0,7,8,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x64c5a8caaa90730839468c41852082902),(1177,p 0x3262d45513c73982108),(588,p 0x9a239ce),(1177,p 0x4210)] ?_
  decide +kernel

theorem step40946 : Forces 13 101 9 [1,5,4,0,7,0,8,0,0,3,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step224955 : Forces 13 101 12 [1,5,4,0,7,0,0,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step224956 : Forces 13 101 12 [1,5,4,11,7,0,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step318216 : Forces 13 101 13 [1,5,4,0,7,11,0,8,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step318217 : Forces 13 101 13 [1,5,4,12,7,11,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step387295 : Forces 13 101 14 [1,5,4,0,7,11,12,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387296 : Forces 13 101 14 [1,5,4,13,7,11,12,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step387297 : Forces 13 101 14 [1,5,4,0,7,11,12,8,13,3,0,2] [] Required := by
  refine priced 10005 [(938,p 0x19316a18b48c5a068c41852082902),(625,p 0x64c5a82108)] ?_
  decide +kernel

theorem step387298 : Forces 13 101 14 [1,5,4,0,7,11,12,8,0,3,13,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step318218 : Forces 13 101 13 [1,5,4,0,7,11,12,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step387295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387297⟩, True.intro⟩, step387298⟩, True.intro⟩
  decide +kernel

theorem step318219 : Forces 13 101 13 [1,5,4,0,7,11,0,8,12,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x19316a18b48c5a0a92730839468c41862083102),(535,p 0x19316a18b48c5a0a92730839468c41852082902),(179,p 0x19316a18b48c5a0a90730839468c41852082902),(714,p 0x3262d44473982108)] ?_
  decide +kernel

theorem step318220 : Forces 13 101 13 [1,5,4,0,7,11,0,8,0,3,12,2] [] Required := by
  refine priced 2 [(1,p 0x525220e7122106)] ?_
  decide +kernel

theorem step224957 : Forces 13 101 12 [1,5,4,0,7,11,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step318216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318217⟩, True.intro⟩, True.intro⟩, step318218⟩, True.intro⟩, step318219⟩, True.intro⟩, step318220⟩, True.intro⟩
  decide +kernel

theorem step318221 : Forces 13 101 13 [1,5,4,0,7,0,11,8,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step318222 : Forces 13 101 13 [1,5,4,12,7,0,11,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step318223 : Forces 13 101 13 [1,5,4,0,7,12,11,8,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step318224 : Forces 13 101 13 [1,5,4,0,7,0,11,8,12,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step318225 : Forces 13 101 13 [1,5,4,0,7,0,11,8,0,3,12,2] [] Required := by
  refine priced 2 [(1,p 0x14948d18c5122106)] ?_
  decide +kernel

theorem step224958 : Forces 13 101 12 [1,5,4,0,7,0,11,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step318221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318222⟩, True.intro⟩, step318223⟩, True.intro⟩, True.intro⟩, step318224⟩, True.intro⟩, step318225⟩, True.intro⟩
  decide +kernel

theorem step224959 : Forces 13 101 12 [1,5,4,0,7,0,0,8,11,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41544831468c41852082902),(2,p 0x3262d444f18c5162106),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step224960 : Forces 13 101 12 [1,5,4,0,7,0,0,8,0,3,11,2] [] Required := by
  refine priced 5 [(1,p 0x2a4a5044d18c5162106),(1,p 0x14948f3463142108),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step146412 : Forces 13 101 11 [1,5,4,0,7,0,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step224955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224956⟩, True.intro⟩, step224957⟩, step224958⟩, True.intro⟩, step224959⟩, True.intro⟩, step224960⟩, True.intro⟩
  decide +kernel

theorem step85116 : Forces 13 101 10 [1,5,4,0,7,0,0,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step146412
  decide +kernel

theorem step40947 : Forces 13 101 9 [1,5,4,0,7,0,0,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step85116
  decide +kernel

theorem step40948 : Forces 13 101 9 [1,5,4,0,7,0,0,0,8,3,0,2] [] Required := by
  refine priced 9998 [(238,p 0x64c5a862d265554931478c41862083102),(476,p 0x64c5a862d255544731468a41852082902),(873,p 0x19316a18b49544f1cc5162106),(80,p 0x89e318c),(238,p 0x1e318c)] ?_
  decide +kernel

theorem step40949 : Forces 13 101 9 [1,5,4,0,7,0,0,0,0,3,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step18420 : Forces 13 101 8 [1,5,4,0,7,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40944⟩, True.intro⟩, step40945⟩, step40946⟩, step40947⟩, step40948⟩, True.intro⟩, step40949⟩, True.intro⟩
  decide +kernel

theorem step40950 : Forces 13 101 9 [1,5,4,0,0,7,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step40951 : Forces 13 101 9 [1,5,4,8,0,7,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step40952 : Forces 13 101 9 [1,5,4,0,8,7,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x64c5a8caaa90730839468c41852082902),(1177,p 0x3262d45513c73982108),(588,p 0x9a239ce),(1177,p 0x4210)] ?_
  decide +kernel

theorem step40953 : Forces 13 101 9 [1,5,4,0,0,7,8,0,0,3,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8aaa420e21061e58841842082102),(833,p 0xc98b51544841c6922106),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step40954 : Forces 13 101 9 [1,5,4,0,0,7,0,8,0,3,0,2] [] Required := by
  refine priced 10001 [(1250,p 0x64c5a8a94941120e61e58841842082102),(417,p 0x64c5a8a9494111ce61a58841842082102),(833,p 0x19316a2a52504473986922106),(2083,p 0x294a)] ?_
  decide +kernel

theorem step40955 : Forces 13 101 9 [1,5,4,0,0,7,0,0,8,3,0,2] [] Required := by
  refine priced 10000 [(337,p 0x64c5a862d265528e62278c41862083102),(112,p 0x64c5a862d255520e61e68a41842082102),(506,p 0x64c5a862d255320e61e68a41842082102),(112,p 0x64c5a862d255320e61e58841842082102),(731,p 0x3262d44cf1ce61a2108)] ?_
  decide +kernel

theorem step40956 : Forces 13 101 9 [1,5,4,0,0,7,0,0,0,3,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step18421 : Forces 13 101 8 [1,5,4,0,0,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40951⟩, step40952⟩, True.intro⟩, step40953⟩, step40954⟩, step40955⟩, True.intro⟩, step40956⟩, True.intro⟩
  decide +kernel

theorem step18422 : Forces 13 101 8 [1,5,4,0,0,0,7,0,0,3,0,2] [] Required := by
  refine priced 9999 [(213,p 0xc98b51954a41c9a268c41852082902),(425,p 0xc98b51954a41c89e68a41852082902),(319,p 0xc98b51954a41c89e58a41842082102),(1064,p 0x3262d455121071e6922106),(745,p 0x21081a294a)] ?_
  decide +kernel

theorem step18423 : Forces 13 101 8 [1,5,4,0,0,0,0,7,0,3,0,2] [] Required := by
  refine priced 9999 [(526,p 0xc98b5192d282a8a268c41852082902),(527,p 0xc98b51529282279a58841842082102),(1052,p 0x3262d45494a089e6922106),(1053,p 0x79a294a)] ?_
  decide +kernel

theorem step18424 : Forces 13 101 8 [1,5,4,0,0,0,0,0,7,3,0,2] [] Required := by
  refine collision 0 3 8 10 10 ?_
  decide +kernel

theorem step18425 : Forces 13 101 8 [1,5,4,0,0,0,0,0,0,3,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step8495 : Forces 13 101 7 [1,5,4,0,0,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18419⟩, step18420⟩, step18421⟩, step18422⟩, step18423⟩, step18424⟩, True.intro⟩, step18425⟩, True.intro⟩
  decide +kernel

theorem step3246 : Forces 13 101 6 [1,5,4,0,0,0,0,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step8495
  decide +kernel

theorem step3247 : Forces 13 101 6 [1,0,4,5,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(168,p 0x19316a32caeaa2414820a31a3082),(207,p 0x19316a32baa89e314818a3162882),(142,p 0x19316a32aa689e314818a3122082),(265,p 0x19316a32aa289e314818a3122082),(142,p 0x19316a32aa289e314814a3122082),(206,p 0x19316a32aa289a294814a3122082),(214,p 0x19316a2aaa2896294814a3122082),(142,p 0xc98b5154d144b14a4122082),(271,p 0x64c5a889e318c)] ?_
  decide +kernel

end Pure13L101

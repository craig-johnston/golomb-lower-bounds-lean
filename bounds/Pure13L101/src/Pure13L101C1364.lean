import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17466 : Forces 13 101 8 [1,5,4,0,0,0,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a278a41852082902),(1,p 0x1965925282689e68841842082102),(1,p 0x1965325282279a2908)] ?_
  decide +kernel

theorem step17467 : Forces 13 101 8 [1,5,4,7,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0xcb2c9894134d11ca40a51852882942),(313,p 0x1965529282689a2948),(937,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step38953 : Forces 13 101 9 [1,5,4,0,7,0,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step38954 : Forces 13 101 9 [1,5,4,8,7,0,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step38955 : Forces 13 101 9 [1,5,4,0,7,8,0,3,0,0,0,2] [] Required := by
  refine priced 10002 [(370,p 0x65964c4a0a92730839468c41862083102),(371,p 0x65954a4a0992730839468c41852082902),(1852,p 0xcaa992940839c2108),(926,p 0x325294),(1666,p 0x5294)] ?_
  decide +kernel

theorem step38956 : Forces 13 101 9 [1,5,4,0,7,0,8,3,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x65954a4a0524e44831458a41842082102),(2,p 0x32a9294863182108)] ?_
  decide +kernel

theorem step38957 : Forces 13 101 9 [1,5,4,0,7,0,0,3,8,0,0,2] [] Required := by
  refine priced 10002 [(227,p 0x659314918a4154c931478c41862083102),(409,p 0x659314918a4154c831468a41852082902),(228,p 0x659314914a4134c831468a41852082902),(91,p 0x659294914a41344631458a41842082102),(772,p 0x3252944463182108),(818,p 0x64a528318c)] ?_
  decide +kernel

theorem step220596 : Forces 13 101 12 [1,5,4,0,7,0,0,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step220597 : Forces 13 101 12 [1,5,4,11,7,0,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step313911 : Forces 13 101 13 [1,5,4,0,7,11,0,3,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step313912 : Forces 13 101 13 [1,5,4,12,7,11,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step313913 : Forces 13 101 13 [1,5,4,0,7,11,12,3,0,8,0,2] [] Required := by
  refine priced 16 [(1,p 0xc98b519312814938949868c41852082902),(1,p 0x64c5a8a94940949c58a41842082102)] ?_
  decide +kernel

theorem step313914 : Forces 13 101 13 [1,5,4,0,7,11,0,3,12,8,0,2] [] Required := by
  refine priced 20 [(2,p 0x19316a18b48c5a0a92730839468c41852082902),(1,p 0xc5ac41ce)] ?_
  decide +kernel

theorem step384510 : Forces 13 101 14 [1,5,4,0,7,11,0,3,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384511 : Forces 13 101 14 [1,5,4,13,7,11,0,3,0,8,12,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step440239 : Forces 13 101 16 [1,5,4,0,7,11,13,3,0,8,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step440240 : Forces 13 101 16 [1,5,4,15,7,11,13,3,0,8,12,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step440241 : Forces 13 101 16 [1,5,4,0,7,11,13,3,15,8,12,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step422310 : Forces 13 101 15 [1,5,4,0,7,11,13,3,0,8,12,2] [] Required := by
  refine splitGap ?_ step440239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384512 : Forces 13 101 14 [1,5,4,0,7,11,13,3,0,8,12,2] [] Required := by
  refine advance 10 12 ?_ step422310
  decide +kernel

theorem step384513 : Forces 13 101 14 [1,5,4,0,7,11,0,3,13,8,12,2] [] Required := by
  refine priced 9 [(1,p 0xa92730839468a41852082902)] ?_
  decide +kernel

theorem step313915 : Forces 13 101 13 [1,5,4,0,7,11,0,3,0,8,12,2] [] Required := by
  refine splitGap ?_ step384510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384511⟩, True.intro⟩, True.intro⟩, step384512⟩, True.intro⟩, step384513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220598 : Forces 13 101 12 [1,5,4,0,7,11,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step313911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313912⟩, True.intro⟩, True.intro⟩, step313913⟩, True.intro⟩, step313914⟩, True.intro⟩, step313915⟩, True.intro⟩
  decide +kernel

theorem step220599 : Forces 13 101 12 [1,5,4,0,7,0,11,3,0,8,0,2] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e4c831468a41852082902),(953,p 0x3262d454a4a04a4e44731458a41842082102),(1190,p 0xc5ac318c)] ?_
  decide +kernel

theorem step220600 : Forces 13 101 12 [1,5,4,0,7,0,0,3,11,8,0,2] [] Required := by
  refine priced 10002 [(411,p 0x3262d4316918b4154c831468c41852082902),(222,p 0x3262d4316918b4134c831468c41852082902),(126,p 0x3262d4316916b41344831468a41852082902),(159,p 0x19316a16b49344831458a41852082902),(601,p 0x3262d445118c5122106),(32,p 0xc98b51118c6122106),(31,p 0x316b22318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step220601 : Forces 13 101 12 [1,5,4,0,7,0,0,3,0,8,11,2] [] Required := by
  refine priced 10 [(1,p 0xc98941544831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step142422 : Forces 13 101 11 [1,5,4,0,7,0,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step220596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220597⟩, True.intro⟩, step220598⟩, step220599⟩, True.intro⟩, step220600⟩, True.intro⟩, step220601⟩, True.intro⟩
  decide +kernel

theorem step81604 : Forces 13 101 10 [1,5,4,0,7,0,0,3,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step142422
  decide +kernel

theorem step38958 : Forces 13 101 9 [1,5,4,0,7,0,0,3,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step81604
  decide +kernel

theorem step38959 : Forces 13 101 9 [1,5,4,0,7,0,0,3,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step17468 : Forces 13 101 8 [1,5,4,0,7,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38954⟩, True.intro⟩, step38955⟩, step38956⟩, True.intro⟩, step38957⟩, step38958⟩, step38959⟩, True.intro⟩
  decide +kernel

theorem step38960 : Forces 13 101 9 [1,5,4,0,0,7,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step38961 : Forces 13 101 9 [1,5,4,8,0,7,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step38962 : Forces 13 101 9 [1,5,4,0,8,7,0,3,0,0,0,2] [] Required := by
  refine priced 10002 [(370,p 0x65964c4a0a92730839468c41862083102),(371,p 0x65954a4a0992730839468c41852082902),(1852,p 0xcaa992940839c2108),(926,p 0x325294),(1666,p 0x5294)] ?_
  decide +kernel

theorem step38963 : Forces 13 101 9 [1,5,4,0,0,7,8,3,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x32caa525029272258a41842082102),(2,p 0x6552529162108)] ?_
  decide +kernel

theorem step38964 : Forces 13 101 9 [1,5,4,0,0,7,0,3,8,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a41524e62268c41852082902),(834,p 0x32529420e7162108),(833,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step38965 : Forces 13 101 9 [1,5,4,0,0,7,0,3,0,8,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a48841842082102),(2,p 0x294a)] ?_
  decide +kernel

theorem step38966 : Forces 13 101 9 [1,5,4,0,0,7,0,3,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step17469 : Forces 13 101 8 [1,5,4,0,0,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38961⟩, step38962⟩, True.intro⟩, step38963⟩, True.intro⟩, step38964⟩, step38965⟩, step38966⟩, True.intro⟩
  decide +kernel

theorem step17470 : Forces 13 101 8 [1,5,4,0,0,0,7,3,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 10 ?_
  decide +kernel

theorem step17471 : Forces 13 101 8 [1,5,4,0,0,0,0,3,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 10 ?_
  decide +kernel

theorem step38967 : Forces 13 101 9 [1,5,4,0,0,0,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step38968 : Forces 13 101 9 [1,5,4,8,0,0,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step220602 : Forces 13 101 12 [1,5,4,0,8,0,0,3,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step220603 : Forces 13 101 12 [1,5,4,11,8,0,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step313916 : Forces 13 101 13 [1,5,4,0,8,11,0,3,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step313917 : Forces 13 101 13 [1,5,4,12,8,11,0,3,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step313918 : Forces 13 101 13 [1,5,4,0,8,11,12,3,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0xc98b519312814938949868c41852082902),(1,p 0x64c5a8a94940949c58a41842082102)] ?_
  decide +kernel

theorem step313919 : Forces 13 101 13 [1,5,4,0,8,11,0,3,12,7,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step313920 : Forces 13 101 13 [1,5,4,0,8,11,0,3,0,7,12,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step220604 : Forces 13 101 12 [1,5,4,0,8,11,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step313916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313917⟩, True.intro⟩, True.intro⟩, step313918⟩, True.intro⟩, step313919⟩, True.intro⟩, step313920⟩, True.intro⟩
  decide +kernel

theorem step220605 : Forces 13 101 12 [1,5,4,0,8,0,11,3,0,7,0,2] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e4c831468a41852082902),(953,p 0x3262d454a4a04a4e44731458a41842082102),(1190,p 0xc5ac318c)] ?_
  decide +kernel

theorem step220606 : Forces 13 101 12 [1,5,4,0,8,0,0,3,11,7,0,2] [] Required := by
  refine priced 10002 [(411,p 0x3262d4316918b4154c831468c41852082902),(222,p 0x3262d4316918b4134c831468c41852082902),(126,p 0x3262d4316916b41344831468a41852082902),(159,p 0x19316a16b49344831458a41852082902),(601,p 0x3262d445118c5122106),(32,p 0xc98b51118c6122106),(31,p 0x316b22318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step220607 : Forces 13 101 12 [1,5,4,0,8,0,0,3,0,7,11,2] [] Required := by
  refine priced 10 [(1,p 0xc98941544831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step142423 : Forces 13 101 11 [1,5,4,0,8,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step220602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220603⟩, True.intro⟩, step220604⟩, step220605⟩, True.intro⟩, step220606⟩, True.intro⟩, step220607⟩, True.intro⟩
  decide +kernel

theorem step81605 : Forces 13 101 10 [1,5,4,0,8,0,0,3,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step142423
  decide +kernel

theorem step38969 : Forces 13 101 9 [1,5,4,0,8,0,0,3,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step81605
  decide +kernel

theorem step38970 : Forces 13 101 9 [1,5,4,0,0,8,0,3,0,7,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a48841842082102),(2,p 0x294a)] ?_
  decide +kernel

theorem step38971 : Forces 13 101 9 [1,5,4,0,0,0,8,3,0,7,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94940a49c8a258a41842082102),(2,p 0x18b5894a46962108)] ?_
  decide +kernel

theorem step38972 : Forces 13 101 9 [1,5,4,0,0,0,0,3,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682eaa689041862083102),(104,p 0x64c5a862d231682eaa678e41862083102),(48,p 0x64c5a862d231682eaa278e41862083102),(19,p 0x64c5a862d231682e8a278e41852082902),(200,p 0x64c5a862d231682e8a268c41852082902),(200,p 0x64c5a862d231682a8a268c41852082902),(19,p 0x64c5a862d22d682a8a268c41852082902),(19,p 0x64c5a862d22d682289e68a41852082902),(57,p 0x64c5a862d22d682289e58a41842082102),(38,p 0x3262d431692289e58a41842082102),(19,p 0x19316a2289a58a41842082102),(915,p 0x64c5a889e6922106)] ?_
  decide +kernel

theorem step38973 : Forces 13 101 9 [1,5,4,0,0,0,0,3,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step17472 : Forces 13 101 8 [1,5,4,0,0,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step38967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38968⟩, step38969⟩, step38970⟩, step38971⟩, True.intro⟩, step38972⟩, True.intro⟩, step38973⟩, True.intro⟩
  decide +kernel

theorem step17473 : Forces 13 101 8 [1,5,4,0,0,0,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step8096 : Forces 13 101 7 [1,5,4,0,0,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step17466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17467⟩, step17468⟩, step17469⟩, step17470⟩, True.intro⟩, step17471⟩, step17472⟩, step17473⟩, True.intro⟩
  decide +kernel

theorem step3127 : Forces 13 101 6 [1,5,4,0,0,0,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step8096
  decide +kernel

theorem step3128 : Forces 13 101 6 [1,0,4,5,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10004 [(31,p 0x19659312832ca2414820a3162882),(62,p 0x196593128329a2394818a3162882),(308,p 0x1965931282689e314818a3122082),(772,p 0x1965529282689e314814a3122082),(308,p 0x1965529282689a314814a3122082),(62,p 0x1965525282689a294814a3122082),(31,p 0x1965525282289a294814a3122082),(62,p 0x19655252822896294814a3122082)] ?_
  decide +kernel

end Pure13L101

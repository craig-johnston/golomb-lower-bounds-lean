import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6142 : Forces 13 101 7 [1,0,5,0,4,0,0,0,2,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step28762 : Forces 13 101 9 [1,6,5,0,4,0,0,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step28763 : Forces 13 101 9 [1,6,5,8,4,0,0,0,2,0,0,3] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step28764 : Forces 13 101 9 [1,6,5,0,4,8,0,0,2,0,0,3] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step61320 : Forces 13 101 10 [1,6,5,0,4,0,8,0,2,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step61321 : Forces 13 101 10 [1,6,5,9,4,0,8,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step61322 : Forces 13 101 10 [1,6,5,0,4,9,8,0,2,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x1964c524a92838941868a41852082902),(2,p 0x32a94a4894202108),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step61323 : Forces 13 101 10 [1,6,5,0,4,0,8,9,2,0,0,3] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step61324 : Forces 13 101 10 [1,6,5,0,4,0,8,0,2,9,0,3] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step61325 : Forces 13 101 10 [1,6,5,0,4,0,8,0,2,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28765 : Forces 13 101 9 [1,6,5,0,4,0,8,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step61320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61321⟩, True.intro⟩, step61322⟩, True.intro⟩, step61323⟩, True.intro⟩, step61324⟩, step61325⟩, True.intro⟩
  decide +kernel

theorem step28766 : Forces 13 101 9 [1,6,5,0,4,0,0,8,2,0,0,3] [] Required := by
  refine priced 20 [(2,p 0x659314918a4154c831468c41852082902),(1,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step28767 : Forces 13 101 9 [1,6,5,0,4,0,0,0,2,8,0,3] [] Required := by
  refine priced 10000 [(313,p 0x64c5a862d25d54c731468c41852082902),(156,p 0x64c5a862d25554c731468c41852082902),(312,p 0x64c5a862d25533c731468a41852082902),(625,p 0x19316a18b4954cf1cc5162106),(625,p 0x62d64cf3c63142108),(313,p 0x1e318c)] ?_
  decide +kernel

theorem step28768 : Forces 13 101 9 [1,6,5,0,4,0,0,0,2,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step13170 : Forces 13 101 8 [1,6,5,0,4,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28763⟩, True.intro⟩, step28764⟩, step28765⟩, step28766⟩, True.intro⟩, step28767⟩, step28768⟩, True.intro⟩
  decide +kernel

theorem step6143 : Forces 13 101 7 [1,6,5,0,4,0,0,0,2,0,0,3] [] Required := by
  refine advance 0 2 ?_ step13170
  decide +kernel

theorem step6144 : Forces 13 101 7 [1,0,5,6,4,0,0,0,2,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step6145 : Forces 13 101 7 [1,0,5,0,4,6,0,0,2,0,0,3] [] Required := by
  refine priced 9999 [(642,p 0xcb2629265524e612728f1c831a3082),(336,p 0xcb262924d31ce60e728b10830e1882),(28,p 0x195ca52499e39cc1ce50e1882),(419,p 0x32b94a4931ce70e1882),(28,p 0x32a94a4931ce70e1882),(83,p 0xcaa52921ce70e1882)] ?_
  decide +kernel

theorem step6146 : Forces 13 101 7 [1,0,5,0,4,0,6,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629264a41c992628f1c83162882),(1,p 0xcb262924c941c78e628b14830e1882),(2,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step6147 : Forces 13 101 7 [1,0,5,0,4,0,0,6,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d1883162882)] ?_
  decide +kernel

theorem step6148 : Forces 13 101 7 [1,0,5,0,4,0,0,0,2,6,0,3] [] Required := by
  refine priced 10002 [(172,p 0xc98b50c5a4caa990628f1c831a3082),(173,p 0xc98b50c5a4ca6990628f1483162882),(172,p 0xc98b50c5a4aa698e628f1483162882),(1035,p 0xc98b50c5a4aa678e628b14830e1882)] ?_
  decide +kernel

theorem step13171 : Forces 13 101 8 [1,0,5,0,4,0,0,0,2,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step114032 : Forces 13 101 11 [1,7,5,0,4,0,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step114033 : Forces 13 101 11 [1,7,5,10,4,0,0,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step181956 : Forces 13 101 12 [1,7,5,0,4,10,0,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181957 : Forces 13 101 12 [1,7,5,11,4,10,0,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step434172 : Forces 13 101 16 [1,7,5,0,4,10,11,0,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434173 : Forces 13 101 16 [1,7,5,15,4,10,11,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step445181 : Forces 13 101 17 [1,7,5,0,4,10,11,15,2,0,6,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445182 : Forces 13 101 17 [1,7,5,16,4,10,11,15,2,0,6,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step445183 : Forces 13 101 17 [1,7,5,0,4,10,11,15,2,16,6,3] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step434174 : Forces 13 101 16 [1,7,5,0,4,10,11,15,2,0,6,3] [] Required := by
  refine splitGap ?_ step445181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434175 : Forces 13 101 16 [1,7,5,0,4,10,11,0,2,15,6,3] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step408829 : Forces 13 101 15 [1,7,5,0,4,10,11,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step434172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434174⟩, True.intro⟩, step434175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358696 : Forces 13 101 14 [1,7,5,0,4,10,11,0,2,0,6,3] [] Required := by
  refine advance 4 6 ?_ step408829
  decide +kernel

theorem step269733 : Forces 13 101 13 [1,7,5,0,4,10,11,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358696
  decide +kernel

theorem step181958 : Forces 13 101 12 [1,7,5,0,4,10,11,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269733
  decide +kernel

theorem step181959 : Forces 13 101 12 [1,7,5,0,4,10,0,11,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181960 : Forces 13 101 12 [1,7,5,0,4,10,0,0,2,11,6,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step114034 : Forces 13 101 11 [1,7,5,0,4,10,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181957⟩, True.intro⟩, True.intro⟩, step181958⟩, step181959⟩, True.intro⟩, step181960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181961 : Forces 13 101 12 [1,7,5,0,4,0,10,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181962 : Forces 13 101 12 [1,7,5,11,4,0,10,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step408830 : Forces 13 101 15 [1,7,5,0,4,11,10,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408831 : Forces 13 101 15 [1,7,5,14,4,11,10,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449404 : Forces 13 101 18 [1,7,5,0,4,11,10,14,2,0,6,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449405 : Forces 13 101 18 [1,7,5,17,4,11,10,14,2,0,6,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step449406 : Forces 13 101 18 [1,7,5,0,4,11,10,14,2,17,6,3] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step445184 : Forces 13 101 17 [1,7,5,0,4,11,10,14,2,0,6,3] [] Required := by
  refine splitGap ?_ step449404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434176 : Forces 13 101 16 [1,7,5,0,4,11,10,14,2,0,6,3] [] Required := by
  refine advance 7 9 ?_ step445184
  decide +kernel

theorem step408832 : Forces 13 101 15 [1,7,5,0,4,11,10,14,2,0,6,3] [] Required := by
  refine advance 4 6 ?_ step434176
  decide +kernel

theorem step408833 : Forces 13 101 15 [1,7,5,0,4,11,10,0,2,14,6,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step358697 : Forces 13 101 14 [1,7,5,0,4,11,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408832⟩, True.intro⟩, step408833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269734 : Forces 13 101 13 [1,7,5,0,4,11,10,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step358697
  decide +kernel

theorem step181963 : Forces 13 101 12 [1,7,5,0,4,11,10,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step269734
  decide +kernel

theorem step181964 : Forces 13 101 12 [1,7,5,0,4,0,10,11,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181965 : Forces 13 101 12 [1,7,5,0,4,0,10,0,2,11,6,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step114035 : Forces 13 101 11 [1,7,5,0,4,0,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181962⟩, True.intro⟩, step181963⟩, True.intro⟩, step181964⟩, True.intro⟩, step181965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114036 : Forces 13 101 11 [1,7,5,0,4,0,0,10,2,0,6,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step114037 : Forces 13 101 11 [1,7,5,0,4,0,0,0,2,10,6,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step61326 : Forces 13 101 10 [1,7,5,0,4,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step114032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114033⟩, True.intro⟩, step114034⟩, step114035⟩, step114036⟩, True.intro⟩, step114037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28769 : Forces 13 101 9 [1,7,5,0,4,0,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61326
  decide +kernel

theorem step13172 : Forces 13 101 8 [1,7,5,0,4,0,0,0,2,0,6,3] [] Required := by
  refine advance 0 2 ?_ step28769
  decide +kernel

theorem step13173 : Forces 13 101 8 [1,0,5,7,4,0,0,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step13174 : Forces 13 101 8 [1,0,5,0,4,7,0,0,2,0,6,3] [] Required := by
  refine priced 10000 [(649,p 0x32629265524e612728f18831a3082),(390,p 0x3262924d31ce60e728b10830e1882),(130,p 0x3262924cf1ce60e728b10830e1882),(195,p 0xa94a4931ce70e1882),(324,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step13175 : Forces 13 101 8 [1,0,5,0,4,0,7,0,2,0,6,3] [] Required := by
  refine priced 10000 [(208,p 0x32629264a41c992628f1c831a3082),(417,p 0x32629264a41c992628f1883162882),(625,p 0x3262924c941c78e628b14830e1882),(1042,p 0xa1082)] ?_
  decide +kernel

theorem step13176 : Forces 13 101 8 [1,0,5,0,4,0,0,7,2,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step13177 : Forces 13 101 8 [1,0,5,0,4,0,0,0,2,7,6,3] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step6149 : Forces 13 101 7 [1,0,5,0,4,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step13171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13172⟩, True.intro⟩, step13173⟩, True.intro⟩, step13174⟩, step13175⟩, step13176⟩, True.intro⟩, step13177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2368 : Forces 13 101 6 [1,0,5,0,4,0,0,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step6142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6143⟩, True.intro⟩, step6144⟩, True.intro⟩, step6145⟩, step6146⟩, step6147⟩, True.intro⟩, step6148⟩, step6149⟩, True.intro⟩
  decide +kernel

theorem step2369 : Forces 13 101 6 [1,0,0,5,4,0,0,0,2,0,0,3] [] Required := by
  refine priced 73 [(1,p 0x1964c524caa99262883106962882),(5,p 0x1964c524ca699062873105962882),(2,p 0x1964c524aa678e62873105962882),(4,p 0xc94a50f18c60a1082)] ?_
  decide +kernel

theorem step2370 : Forces 13 101 6 [1,0,0,0,4,5,0,0,2,0,0,3] [] Required := by
  refine priced 10003 [(674,p 0x1964c524caa51cc24e51e69a3082),(77,p 0x1964c524aa649cc20e51a48e1882),(311,p 0x1964c52499e39cc1ce51a38e1882),(182,p 0x3252943c739838a1082),(492,p 0xc5ac38a1082),(181,p 0x316b0a1082)] ?_
  decide +kernel

theorem step6150 : Forces 13 101 7 [1,0,0,0,4,0,5,0,2,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step28770 : Forces 13 101 9 [1,6,0,0,4,0,5,0,2,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step28771 : Forces 13 101 9 [1,6,8,0,4,0,5,0,2,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0x65931492e520e4c931478c41852082902),(666,p 0x1964c524992838f1cc5162906)] ?_
  decide +kernel

theorem step28772 : Forces 13 101 9 [1,6,0,8,4,0,5,0,2,0,0,3] [] Required := by
  refine priced 10001 [(106,p 0x659314932620e54931441883c618830c2),(320,p 0x659314932520e4c831439882c518828c2),(319,p 0x65931492a520e4c731439882c518828c2),(319,p 0x65931492a4a0e4c731439882c518828c2),(319,p 0x1954a524318c)] ?_
  decide +kernel

theorem step28773 : Forces 13 101 9 [1,6,0,0,4,8,5,0,2,0,0,3] [] Required := by
  refine priced 9998 [(649,p 0x6593149325a0e290612828f3c618830c2),(390,p 0x6592d4912840b1c318818c2),(130,p 0x65529491084091c318818c2)] ?_
  decide +kernel

theorem step28774 : Forces 13 101 9 [1,6,0,0,4,0,5,8,2,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step28775 : Forces 13 101 9 [1,6,0,0,4,0,5,0,2,8,0,3] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c98e628f2c518828c2),(185,p 0x64c5a862d254941c78e628d24418820c2),(370,p 0x64c5a862d254941c78e628d24418818c2),(185,p 0x64c5a862d254941c78e628b24418818c2),(371,p 0x64c5a862d254941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step61327 : Forces 13 101 10 [1,6,0,0,4,0,5,0,2,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step114038 : Forces 13 101 11 [1,6,9,0,4,0,5,0,2,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step114039 : Forces 13 101 11 [1,6,9,10,4,0,5,0,2,0,8,3] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step114040 : Forces 13 101 11 [1,6,9,0,4,10,5,0,2,0,8,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step114041 : Forces 13 101 11 [1,6,9,0,4,0,5,10,2,0,8,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step114042 : Forces 13 101 11 [1,6,9,0,4,0,5,0,2,10,8,3] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step61328 : Forces 13 101 10 [1,6,9,0,4,0,5,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step114038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114039⟩, True.intro⟩, step114040⟩, True.intro⟩, step114041⟩, True.intro⟩, step114042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61329 : Forces 13 101 10 [1,6,0,9,4,0,5,0,2,0,8,3] [] Required := by
  refine priced 17 [(1,p 0x19314932520e4c9314398834518828c2),(1,p 0x1931492a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step61330 : Forces 13 101 10 [1,6,0,0,4,9,5,0,2,0,8,3] [] Required := by
  refine priced 10000 [(169,p 0x1931492e520e250612828f3c618830c2),(339,p 0x1931492e520e250612828f34518828c2),(170,p 0x1931492a520e250612828f34518828c2),(678,p 0x64c524992838b24318818c2)] ?_
  decide +kernel

theorem step61331 : Forces 13 101 10 [1,6,0,0,4,0,5,9,2,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step61332 : Forces 13 101 10 [1,6,0,0,4,0,5,0,2,9,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step28776 : Forces 13 101 9 [1,6,0,0,4,0,5,0,2,0,8,3] [] Required := by
  refine splitGap ?_ step61327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61328⟩, step61329⟩, True.intro⟩, step61330⟩, True.intro⟩, step61331⟩, True.intro⟩, step61332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13178 : Forces 13 101 8 [1,6,0,0,4,0,5,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step28770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28771⟩, step28772⟩, True.intro⟩, step28773⟩, True.intro⟩, step28774⟩, True.intro⟩, step28775⟩, step28776⟩, True.intro⟩
  decide +kernel

theorem step6151 : Forces 13 101 7 [1,6,0,0,4,0,5,0,2,0,0,3] [] Required := by
  refine advance 0 2 ?_ step13178
  decide +kernel

theorem step6152 : Forces 13 101 7 [1,0,6,0,4,0,5,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2629264a41c992628f1c83162882),(1,p 0xcb262924c941c78e628b14830e1882),(2,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step6153 : Forces 13 101 7 [1,0,0,6,4,0,5,0,2,0,0,3] [] Required := by
  refine priced 10004 [(755,p 0xcb2629264b41c99062873107962882),(236,p 0xcb262924c941c78e62873105922082),(47,p 0xcb262923c731438a1082)] ?_
  decide +kernel

theorem step6154 : Forces 13 101 7 [1,0,0,0,4,6,5,0,2,0,0,3] [] Required := by
  refine priced 10001 [(463,p 0xcb2629264c41c5a0c29052679e3882),(247,p 0x32c98a49325071a48e1882),(31,p 0x32c96a49325071648e1882),(92,p 0xcb25a9221081638e1882),(155,p 0x6592d491638e1882),(92,p 0x65529491238e1882),(926,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step6155 : Forces 13 101 7 [1,0,0,0,4,0,5,6,2,0,0,3] [] Required := by
  refine priced 10001 [(85,p 0xcb26292314818a39528c51e6962882),(257,p 0xcb26292314814a39324c51e6962882),(85,p 0xcb26292314814a39324c51e5962882),(513,p 0x659314918a41320c51e5962882),(86,p 0x659314918a41320c51648e1882)] ?_
  decide +kernel

theorem step6156 : Forces 13 101 7 [1,0,0,0,4,0,5,0,2,6,0,3] [] Required := by
  refine priced 10004 [(158,p 0xc98b50c5a4c98839528c51e79a3082),(17,p 0xc98b50c5a4c98839528c51e6962882),(158,p 0xc98b50c5a4c96839524c51e6962882),(403,p 0xc98b50c5a4a94838f1cc51e5962882),(367,p 0xc98b50c5a4a92838f1cc51648e1882),(368,p 0x3262d4316912840f1cc51638e1882),(429,p 0xa1082)] ?_
  decide +kernel

theorem step13179 : Forces 13 101 8 [1,0,0,0,4,0,5,0,2,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step114043 : Forces 13 101 11 [1,7,0,0,4,0,5,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step181966 : Forces 13 101 12 [1,7,10,0,4,0,5,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181967 : Forces 13 101 12 [1,7,10,11,4,0,5,0,2,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269735 : Forces 13 101 13 [1,7,10,0,4,11,5,0,2,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269736 : Forces 13 101 13 [1,7,10,12,4,11,5,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step269737 : Forces 13 101 13 [1,7,10,0,4,11,5,12,2,0,6,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step269738 : Forces 13 101 13 [1,7,10,0,4,11,5,0,2,12,6,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step181968 : Forces 13 101 12 [1,7,10,0,4,11,5,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step269735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269737⟩, True.intro⟩, step269738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181969 : Forces 13 101 12 [1,7,10,0,4,0,5,11,2,0,6,3] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step181970 : Forces 13 101 12 [1,7,10,0,4,0,5,0,2,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step114044 : Forces 13 101 11 [1,7,10,0,4,0,5,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181967⟩, True.intro⟩, step181968⟩, True.intro⟩, step181969⟩, True.intro⟩, step181970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114045 : Forces 13 101 11 [1,7,0,10,4,0,5,0,2,0,6,3] [] Required := by
  refine priced 10000 [(630,p 0x19314932520e4c9314398834518828c2),(236,p 0x1931492a4a0e3c731439882c518828c2),(79,p 0x193149264a0e3c731439882c318818c2),(236,p 0x193149264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step181971 : Forces 13 101 12 [1,7,0,0,4,10,5,0,2,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181972 : Forces 13 101 12 [1,7,11,0,4,10,5,0,2,0,6,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step181973 : Forces 13 101 12 [1,7,0,11,4,10,5,0,2,0,6,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step181974 : Forces 13 101 12 [1,7,0,0,4,10,5,11,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step181975 : Forces 13 101 12 [1,7,0,0,4,10,5,0,2,11,6,3] [] Required := by
  refine collision 4 7 8 11 19 ?_
  decide +kernel

theorem step114046 : Forces 13 101 11 [1,7,0,0,4,10,5,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step181971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181972⟩, step181973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181974⟩, True.intro⟩, step181975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114047 : Forces 13 101 11 [1,7,0,0,4,0,5,10,2,0,6,3] [] Required := by
  refine priced 21 [(1,p 0x19314918a40b51c992628f34518828c2),(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step114048 : Forces 13 101 11 [1,7,0,0,4,0,5,0,2,10,6,3] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628b2c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step61333 : Forces 13 101 10 [1,7,0,0,4,0,5,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step114043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114044⟩, step114045⟩, True.intro⟩, step114046⟩, True.intro⟩, step114047⟩, True.intro⟩, step114048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28777 : Forces 13 101 9 [1,7,0,0,4,0,5,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61333
  decide +kernel

theorem step13180 : Forces 13 101 8 [1,7,0,0,4,0,5,0,2,0,6,3] [] Required := by
  refine advance 0 2 ?_ step28777
  decide +kernel

theorem step13181 : Forces 13 101 8 [1,0,7,0,4,0,5,0,2,0,6,3] [] Required := by
  refine priced 10000 [(208,p 0x32629264a41c992628f1c831a3082),(417,p 0x32629264a41c992628f1883162882),(625,p 0x3262924c941c78e628b14830e1882),(1042,p 0xa1082)] ?_
  decide +kernel

theorem step13182 : Forces 13 101 8 [1,0,0,7,4,0,5,0,2,0,6,3] [] Required := by
  refine priced 10003 [(37,p 0x32629264c41ca92628931079e3882),(406,p 0x32629264c41c99262883105962882),(184,p 0x3262924c941c88e62873105962882),(591,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step13183 : Forces 13 101 8 [1,0,0,0,4,7,5,0,2,0,6,3] [] Required := by
  refine priced 4998 [(128,p 0x32629264c41c5a0c29052679e3882),(513,p 0x193149264a0e21061a58e1882),(513,p 0x38a1082)] ?_
  decide +kernel

theorem step13184 : Forces 13 101 8 [1,0,0,0,4,0,5,7,2,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step13185 : Forces 13 101 8 [1,0,0,0,4,0,5,0,2,7,6,3] [] Required := by
  refine collision 8 10 10 12 9 ?_
  decide +kernel

theorem step6157 : Forces 13 101 7 [1,0,0,0,4,0,5,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step13179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13180⟩, step13181⟩, step13182⟩, True.intro⟩, step13183⟩, True.intro⟩, step13184⟩, True.intro⟩, step13185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2371 : Forces 13 101 6 [1,0,0,0,4,0,5,0,2,0,0,3] [] Required := by
  refine splitGap ?_ step6150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6151⟩, step6152⟩, step6153⟩, True.intro⟩, step6154⟩, True.intro⟩, step6155⟩, True.intro⟩, step6156⟩, step6157⟩, True.intro⟩
  decide +kernel

theorem step2372 : Forces 13 101 6 [1,0,0,0,4,0,0,5,2,0,0,3] [] Required := by
  refine priced 10001 [(286,p 0x1964c52462905d524c51e6962882),(428,p 0x1964c52462904d320c51e5962882),(286,p 0x1964c52462904d320c51a5962882),(71,p 0xc94a51134631438e1882),(72,p 0x32529434631438e1882),(71,p 0x62d634631438e1882)] ?_
  decide +kernel

theorem step2373 : Forces 13 101 6 [1,0,0,0,4,0,0,0,2,5,0,3] [] Required := by
  refine priced 5000 [(55,p 0x19316a18b4995d528c51e79e3882),(110,p 0x19316a18b4994d320c51e5962882),(604,p 0x19316a18b4954cf1cc51a58e1882)] ?_
  decide +kernel

end Pure13L101

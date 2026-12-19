import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14635 : Forces 13 101 8 [1,3,6,0,0,0,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a278a41852082902),(1,p 0x1964c5249a689e68841842082102),(1,p 0x64c5289a279a2908)] ?_
  decide +kernel

theorem step14636 : Forces 13 101 8 [1,3,6,7,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(238,p 0xcb2629255344f1ca40e51862883142),(476,p 0xcb2629255344d18a40a51852882942),(715,p 0x1964a5249a279a2948),(714,p 0x65529492679e294a),(714,p 0x19294a2679e294a)] ?_
  decide +kernel

theorem step33062 : Forces 13 101 9 [1,3,6,0,7,0,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step33063 : Forces 13 101 9 [1,3,6,8,7,0,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step33064 : Forces 13 101 9 [1,3,6,0,7,8,0,0,5,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478c41862083102),(715,p 0xcaa529244739c2108),(714,p 0x19294a2239ce),(714,p 0x64a52839ce)] ?_
  decide +kernel

theorem step203590 : Forces 13 101 12 [1,3,6,0,7,0,8,0,5,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step203591 : Forces 13 101 12 [1,3,6,11,7,0,8,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step294326 : Forces 13 101 13 [1,3,6,0,7,11,8,0,5,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step294327 : Forces 13 101 13 [1,3,6,12,7,11,8,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step294328 : Forces 13 101 13 [1,3,6,0,7,11,8,12,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314914a40a51c68a41852082902),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step372605 : Forces 13 101 14 [1,3,6,0,7,11,8,0,5,12,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step372606 : Forces 13 101 14 [1,3,6,13,7,11,8,0,5,12,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step372607 : Forces 13 101 14 [1,3,6,0,7,11,8,13,5,12,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step415856 : Forces 13 101 15 [1,3,6,0,7,11,8,0,5,12,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step415857 : Forces 13 101 15 [1,3,6,14,7,11,8,0,5,12,13,2] [] Required := by
  refine collision 2 5 9 12 27 ?_
  decide +kernel

theorem step415858 : Forces 13 101 15 [1,3,6,0,7,11,8,14,5,12,13,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step372608 : Forces 13 101 14 [1,3,6,0,7,11,8,0,5,12,13,2] [] Required := by
  refine splitGap ?_ step415856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294329 : Forces 13 101 13 [1,3,6,0,7,11,8,0,5,12,0,2] [] Required := by
  refine splitGap ?_ step372605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372607⟩, True.intro⟩, True.intro⟩, step372608⟩, True.intro⟩
  decide +kernel

theorem step372609 : Forces 13 101 14 [1,3,6,0,7,11,8,0,5,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step372610 : Forces 13 101 14 [1,3,6,13,7,11,8,0,5,0,12,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step372611 : Forces 13 101 14 [1,3,6,0,7,11,8,13,5,0,12,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step372612 : Forces 13 101 14 [1,3,6,0,7,11,8,0,5,13,12,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step294330 : Forces 13 101 13 [1,3,6,0,7,11,8,0,5,0,12,2] [] Required := by
  refine splitGap ?_ step372609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372611⟩, True.intro⟩, step372612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203592 : Forces 13 101 12 [1,3,6,0,7,11,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step294326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294328⟩, True.intro⟩, step294329⟩, step294330⟩, True.intro⟩
  decide +kernel

theorem step203593 : Forces 13 101 12 [1,3,6,0,7,0,8,11,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step294331 : Forces 13 101 13 [1,3,6,0,7,0,8,0,5,11,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step294332 : Forces 13 101 13 [1,3,6,12,7,0,8,0,5,11,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step372613 : Forces 13 101 14 [1,3,6,0,7,12,8,0,5,11,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step372614 : Forces 13 101 14 [1,3,6,13,7,12,8,0,5,11,0,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step372615 : Forces 13 101 14 [1,3,6,0,7,12,8,13,5,11,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step415859 : Forces 13 101 15 [1,3,6,0,7,12,8,0,5,11,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step415860 : Forces 13 101 15 [1,3,6,14,7,12,8,0,5,11,13,2] [] Required := by
  refine collision 0 4 9 11 24 ?_
  decide +kernel

theorem step415861 : Forces 13 101 15 [1,3,6,0,7,12,8,14,5,11,13,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step372616 : Forces 13 101 14 [1,3,6,0,7,12,8,0,5,11,13,2] [] Required := by
  refine splitGap ?_ step415859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294333 : Forces 13 101 13 [1,3,6,0,7,12,8,0,5,11,0,2] [] Required := by
  refine splitGap ?_ step372613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372615⟩, True.intro⟩, True.intro⟩, step372616⟩, True.intro⟩
  decide +kernel

theorem step294334 : Forces 13 101 13 [1,3,6,0,7,0,8,12,5,11,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a862d24c831468a41852082902),(385,p 0x64c5a862d244831458a41852082902),(1538,p 0xc5ac318c)] ?_
  decide +kernel

theorem step294335 : Forces 13 101 13 [1,3,6,0,7,0,8,0,5,11,12,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e44731468a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step203594 : Forces 13 101 12 [1,3,6,0,7,0,8,0,5,11,0,2] [] Required := by
  refine splitGap ?_ step294331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294332⟩, True.intro⟩, step294333⟩, True.intro⟩, step294334⟩, True.intro⟩, True.intro⟩, step294335⟩, True.intro⟩
  decide +kernel

theorem step203595 : Forces 13 101 12 [1,3,6,0,7,0,8,0,5,0,11,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44731468a41852082902),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step128934 : Forces 13 101 11 [1,3,6,0,7,0,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step203590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203591⟩, True.intro⟩, step203592⟩, True.intro⟩, step203593⟩, True.intro⟩, step203594⟩, step203595⟩, True.intro⟩
  decide +kernel

theorem step70980 : Forces 13 101 10 [1,3,6,0,7,0,8,0,5,0,0,2] [] Required := by
  refine advance 0 3 ?_ step128934
  decide +kernel

theorem step33065 : Forces 13 101 9 [1,3,6,0,7,0,8,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step70980
  decide +kernel

theorem step33066 : Forces 13 101 9 [1,3,6,0,7,0,0,8,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a4154c831468c41852082902),(834,p 0xc94a5113463142108),(833,p 0x3252943c63182108)] ?_
  decide +kernel

theorem step33067 : Forces 13 101 9 [1,3,6,0,7,0,0,0,5,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d255544731468a41852082902),(1,p 0x316b2279a318a),(1,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step33068 : Forces 13 101 9 [1,3,6,0,7,0,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14637 : Forces 13 101 8 [1,3,6,0,7,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33063⟩, True.intro⟩, step33064⟩, step33065⟩, step33066⟩, True.intro⟩, step33067⟩, step33068⟩, True.intro⟩
  decide +kernel

theorem step33069 : Forces 13 101 9 [1,3,6,0,0,7,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step33070 : Forces 13 101 9 [1,3,6,8,0,7,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step33071 : Forces 13 101 9 [1,3,6,0,8,7,0,0,5,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478c41862083102),(715,p 0xcaa529244739c2108),(714,p 0x19294a2239ce),(714,p 0x64a52839ce)] ?_
  decide +kernel

theorem step203596 : Forces 13 101 12 [1,3,6,0,0,7,8,0,5,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step203597 : Forces 13 101 12 [1,3,6,11,0,7,8,0,5,0,0,2] [] Required := by
  refine priced 3 [(1,p 0x32a94a49321071a2948)] ?_
  decide +kernel

theorem step203598 : Forces 13 101 12 [1,3,6,0,11,7,8,0,5,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x32c98a495290712830841478c41862083102),(4,p 0x32a94a4894202108),(1,p 0x32a94a4884202108),(2,p 0xc94a5084202108)] ?_
  decide +kernel

theorem step203599 : Forces 13 101 12 [1,3,6,0,0,7,8,11,5,0,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x65529491a48841842082102),(3333,p 0x65529491a2108)] ?_
  decide +kernel

theorem step203600 : Forces 13 101 12 [1,3,6,0,0,7,8,0,5,11,0,2] [] Required := by
  refine priced 9998 [(833,p 0x3262d431692a520e25061e68a41852082902),(834,p 0x62d625081a2108),(1666,p 0x62d62108162108)] ?_
  decide +kernel

theorem step203601 : Forces 13 101 12 [1,3,6,0,0,7,8,0,5,0,11,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step128935 : Forces 13 101 11 [1,3,6,0,0,7,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step203596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203597⟩, step203598⟩, True.intro⟩, True.intro⟩, step203599⟩, True.intro⟩, step203600⟩, step203601⟩, True.intro⟩
  decide +kernel

theorem step70981 : Forces 13 101 10 [1,3,6,0,0,7,8,0,5,0,0,2] [] Required := by
  refine advance 0 3 ?_ step128935
  decide +kernel

theorem step33072 : Forces 13 101 9 [1,3,6,0,0,7,8,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step70981
  decide +kernel

theorem step33073 : Forces 13 101 9 [1,3,6,0,0,7,0,8,5,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659314918a41528e62678c41862083102),(159,p 0x659314914a41324e61e58841842082102),(79,p 0x659314914a41320e61a58841842082102),(159,p 0x6592d4914a41320e61a58841842082102),(159,p 0xcaa52921ce7162108),(1666,p 0x3252941ce7162108),(159,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step33074 : Forces 13 101 9 [1,3,6,0,0,7,0,0,5,8,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d255320e61e68a41842082102),(1,p 0x62d64cf1ce61a2108)] ?_
  decide +kernel

theorem step33075 : Forces 13 101 9 [1,3,6,0,0,7,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14638 : Forces 13 101 8 [1,3,6,0,0,7,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33070⟩, step33071⟩, True.intro⟩, step33072⟩, step33073⟩, True.intro⟩, step33074⟩, step33075⟩, True.intro⟩
  decide +kernel

theorem step33076 : Forces 13 101 9 [1,3,6,0,0,0,7,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step33077 : Forces 13 101 9 [1,3,6,8,0,0,7,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step203602 : Forces 13 101 12 [1,3,6,0,8,0,7,0,5,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step203603 : Forces 13 101 12 [1,3,6,11,8,0,7,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step294336 : Forces 13 101 13 [1,3,6,0,8,11,7,0,5,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step294337 : Forces 13 101 13 [1,3,6,12,8,11,7,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step294338 : Forces 13 101 13 [1,3,6,0,8,11,7,12,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step372617 : Forces 13 101 14 [1,3,6,0,8,11,7,0,5,12,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step372618 : Forces 13 101 14 [1,3,6,13,8,11,7,0,5,12,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step372619 : Forces 13 101 14 [1,3,6,0,8,11,7,13,5,12,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step415862 : Forces 13 101 15 [1,3,6,0,8,11,7,0,5,12,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step415863 : Forces 13 101 15 [1,3,6,14,8,11,7,0,5,12,13,2] [] Required := by
  refine collision 0 5 8 12 32 ?_
  decide +kernel

theorem step415864 : Forces 13 101 15 [1,3,6,0,8,11,7,14,5,12,13,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step372620 : Forces 13 101 14 [1,3,6,0,8,11,7,0,5,12,13,2] [] Required := by
  refine splitGap ?_ step415862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294339 : Forces 13 101 13 [1,3,6,0,8,11,7,0,5,12,0,2] [] Required := by
  refine splitGap ?_ step372617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372619⟩, True.intro⟩, True.intro⟩, step372620⟩, True.intro⟩
  decide +kernel

theorem step372621 : Forces 13 101 14 [1,3,6,0,8,11,7,0,5,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step372622 : Forces 13 101 14 [1,3,6,13,8,11,7,0,5,0,12,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step372623 : Forces 13 101 14 [1,3,6,0,8,11,7,13,5,0,12,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step372624 : Forces 13 101 14 [1,3,6,0,8,11,7,0,5,13,12,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step294340 : Forces 13 101 13 [1,3,6,0,8,11,7,0,5,0,12,2] [] Required := by
  refine splitGap ?_ step372621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372623⟩, True.intro⟩, step372624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203604 : Forces 13 101 12 [1,3,6,0,8,11,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step294336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294338⟩, True.intro⟩, step294339⟩, step294340⟩, True.intro⟩
  decide +kernel

theorem step203605 : Forces 13 101 12 [1,3,6,0,8,0,7,11,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step294341 : Forces 13 101 13 [1,3,6,0,8,0,7,0,5,11,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step294342 : Forces 13 101 13 [1,3,6,12,8,0,7,0,5,11,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step372625 : Forces 13 101 14 [1,3,6,0,8,12,7,0,5,11,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step372626 : Forces 13 101 14 [1,3,6,13,8,12,7,0,5,11,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step372627 : Forces 13 101 14 [1,3,6,0,8,12,7,13,5,11,0,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step415865 : Forces 13 101 15 [1,3,6,0,8,12,7,0,5,11,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step415866 : Forces 13 101 15 [1,3,6,14,8,12,7,0,5,11,13,2] [] Required := by
  refine collision 0 4 9 11 24 ?_
  decide +kernel

theorem step415867 : Forces 13 101 15 [1,3,6,0,8,12,7,14,5,11,13,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step372628 : Forces 13 101 14 [1,3,6,0,8,12,7,0,5,11,13,2] [] Required := by
  refine splitGap ?_ step415865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294343 : Forces 13 101 13 [1,3,6,0,8,12,7,0,5,11,0,2] [] Required := by
  refine splitGap ?_ step372625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372627⟩, True.intro⟩, True.intro⟩, step372628⟩, True.intro⟩
  decide +kernel

theorem step294344 : Forces 13 101 13 [1,3,6,0,8,0,7,12,5,11,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a862d24c831468a41852082902),(385,p 0x64c5a862d244831458a41852082902),(1538,p 0xc5ac318c)] ?_
  decide +kernel

theorem step294345 : Forces 13 101 13 [1,3,6,0,8,0,7,0,5,11,12,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e44731468a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step203606 : Forces 13 101 12 [1,3,6,0,8,0,7,0,5,11,0,2] [] Required := by
  refine splitGap ?_ step294341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294342⟩, True.intro⟩, step294343⟩, True.intro⟩, step294344⟩, True.intro⟩, True.intro⟩, step294345⟩, True.intro⟩
  decide +kernel

theorem step294346 : Forces 13 101 13 [1,3,6,0,8,0,7,0,5,0,11,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step294347 : Forces 13 101 13 [1,3,6,12,8,0,7,0,5,0,11,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step415868 : Forces 13 101 15 [1,3,6,0,8,12,7,0,5,0,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step415869 : Forces 13 101 15 [1,3,6,14,8,12,7,0,5,0,11,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step415870 : Forces 13 101 15 [1,3,6,0,8,12,7,14,5,0,11,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step415871 : Forces 13 101 15 [1,3,6,0,8,12,7,0,5,14,11,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step372629 : Forces 13 101 14 [1,3,6,0,8,12,7,0,5,0,11,2] [] Required := by
  refine splitGap ?_ step415868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415870⟩, True.intro⟩, step415871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294348 : Forces 13 101 13 [1,3,6,0,8,12,7,0,5,0,11,2] [] Required := by
  refine advance 10 12 ?_ step372629
  decide +kernel

theorem step294349 : Forces 13 101 13 [1,3,6,0,8,0,7,12,5,0,11,2] [] Required := by
  refine priced 8 [(1,p 0x64c524529044731458a41852082902),(1,p 0xa528318c),(2,p 0x318c)] ?_
  decide +kernel

theorem step294350 : Forces 13 101 13 [1,3,6,0,8,0,7,0,5,12,11,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e44731468a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step203607 : Forces 13 101 12 [1,3,6,0,8,0,7,0,5,0,11,2] [] Required := by
  refine splitGap ?_ step294346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294347⟩, True.intro⟩, step294348⟩, True.intro⟩, step294349⟩, True.intro⟩, step294350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128936 : Forces 13 101 11 [1,3,6,0,8,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step203602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203603⟩, True.intro⟩, step203604⟩, True.intro⟩, step203605⟩, True.intro⟩, step203606⟩, step203607⟩, True.intro⟩
  decide +kernel

theorem step70982 : Forces 13 101 10 [1,3,6,0,8,0,7,0,5,0,0,2] [] Required := by
  refine advance 0 3 ?_ step128936
  decide +kernel

theorem step33078 : Forces 13 101 9 [1,3,6,0,8,0,7,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step70982
  decide +kernel

theorem step203608 : Forces 13 101 12 [1,3,6,0,0,8,7,0,5,0,0,2] [11] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step203609 : Forces 13 101 12 [1,3,6,11,0,8,7,0,5,0,0,2] [] Required := by
  refine priced 3 [(1,p 0x32a94a49321071a2948)] ?_
  decide +kernel

theorem step294351 : Forces 13 101 13 [1,3,6,0,11,8,7,0,5,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step294352 : Forces 13 101 13 [1,3,6,12,11,8,7,0,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262924c941c420c),(1,p 0xcb252924c941c420c)] ?_
  decide +kernel

theorem step294353 : Forces 13 101 13 [1,3,6,0,11,8,7,12,5,0,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step372630 : Forces 13 101 14 [1,3,6,0,11,8,7,0,5,12,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step372631 : Forces 13 101 14 [1,3,6,13,11,8,7,0,5,12,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step372632 : Forces 13 101 14 [1,3,6,0,11,8,7,13,5,12,0,2] [] Required := by
  refine priced 9998 [(833,p 0xc98b50c5a468a41852082902),(2500,p 0xc5ac2108)] ?_
  decide +kernel

theorem step372633 : Forces 13 101 14 [1,3,6,0,11,8,7,0,5,12,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step294354 : Forces 13 101 13 [1,3,6,0,11,8,7,0,5,12,0,2] [] Required := by
  refine splitGap ?_ step372630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372632⟩, True.intro⟩, True.intro⟩, step372633⟩, True.intro⟩
  decide +kernel

theorem step294355 : Forces 13 101 13 [1,3,6,0,11,8,7,0,5,0,12,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step203610 : Forces 13 101 12 [1,3,6,0,11,8,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step294351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294353⟩, True.intro⟩, step294354⟩, step294355⟩, True.intro⟩
  decide +kernel

theorem step203611 : Forces 13 101 12 [1,3,6,0,0,8,7,11,5,0,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x65529491a48841842082102),(3333,p 0x65529491a2108)] ?_
  decide +kernel

theorem step203612 : Forces 13 101 12 [1,3,6,0,0,8,7,0,5,11,0,2] [] Required := by
  refine priced 9998 [(833,p 0x3262d431692a520e25061e68a41852082902),(834,p 0x62d625081a2108),(1666,p 0x62d62108162108)] ?_
  decide +kernel

theorem step203613 : Forces 13 101 12 [1,3,6,0,0,8,7,0,5,0,11,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step128937 : Forces 13 101 11 [1,3,6,0,0,8,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step203608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203609⟩, step203610⟩, True.intro⟩, True.intro⟩, step203611⟩, True.intro⟩, step203612⟩, step203613⟩, True.intro⟩
  decide +kernel

theorem step70983 : Forces 13 101 10 [1,3,6,0,0,8,7,0,5,0,0,2] [] Required := by
  refine advance 0 3 ?_ step128937
  decide +kernel

theorem step33079 : Forces 13 101 9 [1,3,6,0,0,8,7,0,5,0,0,2] [] Required := by
  refine advance 1 3 ?_ step70983
  decide +kernel

theorem step33080 : Forces 13 101 9 [1,3,6,0,0,0,7,8,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314914a40a51c99e58a41852082902),(1,p 0x64a52879a2108)] ?_
  decide +kernel

theorem step33081 : Forces 13 101 9 [1,3,6,0,0,0,7,0,5,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c89e68a41852082902),(833,p 0x64c5a862d254941c89e58841842082102),(417,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step33082 : Forces 13 101 9 [1,3,6,0,0,0,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step14639 : Forces 13 101 8 [1,3,6,0,0,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33077⟩, step33078⟩, step33079⟩, True.intro⟩, step33080⟩, True.intro⟩, step33081⟩, step33082⟩, True.intro⟩
  decide +kernel

theorem step14640 : Forces 13 101 8 [1,3,6,0,0,0,0,7,5,0,0,2] [] Required := by
  refine priced 10004 [(870,p 0xcb2629231482a9a268c41852082902),(217,p 0x65529492679a48841842082102),(435,p 0x19294a1e6962108),(435,p 0x64a52879a294a),(434,p 0x316b1e318c)] ?_
  decide +kernel

theorem step14641 : Forces 13 101 8 [1,3,6,0,0,0,0,0,5,7,0,2] [] Required := by
  refine priced 10002 [(714,p 0xc98b50c5a4aa689e68a41852082902),(715,p 0xc98b50c5a4aa689e58841842082102),(1428,p 0x2d6b2279a294a)] ?_
  decide +kernel

theorem step14642 : Forces 13 101 8 [1,3,6,0,0,0,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step6823 : Forces 13 101 7 [1,3,6,0,0,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step14635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14636⟩, step14637⟩, step14638⟩, step14639⟩, step14640⟩, True.intro⟩, step14641⟩, step14642⟩, True.intro⟩
  decide +kernel

theorem step14643 : Forces 13 101 8 [1,3,0,6,0,0,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step14644 : Forces 13 101 8 [1,3,7,6,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(238,p 0xcb2629255344f1ca40e51862883142),(476,p 0xcb2629255344d18a40a51852882942),(715,p 0x1964a5249a279a2948),(714,p 0x65529492679e294a),(714,p 0x19294a2679e294a)] ?_
  decide +kernel

end Pure13L101

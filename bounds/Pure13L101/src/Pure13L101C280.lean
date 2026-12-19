import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25889 : Forces 13 101 9 [1,4,0,0,2,0,0,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step109049 : Forces 13 101 11 [1,4,8,0,2,0,0,0,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step109050 : Forces 13 101 11 [1,4,8,10,2,0,0,0,7,0,6,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step109051 : Forces 13 101 11 [1,4,8,0,2,10,0,0,7,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step175742 : Forces 13 101 12 [1,4,8,0,2,0,10,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175743 : Forces 13 101 12 [1,4,8,11,2,0,10,0,7,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175744 : Forces 13 101 12 [1,4,8,0,2,11,10,0,7,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406316 : Forces 13 101 15 [1,4,8,0,2,0,10,11,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406317 : Forces 13 101 15 [1,4,8,14,2,0,10,11,7,0,6,3] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step433130 : Forces 13 101 16 [1,4,8,0,2,14,10,11,7,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433131 : Forces 13 101 16 [1,4,8,15,2,14,10,11,7,0,6,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step433132 : Forces 13 101 16 [1,4,8,0,2,14,10,11,7,15,6,3] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step406318 : Forces 13 101 15 [1,4,8,0,2,14,10,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step433130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406319 : Forces 13 101 15 [1,4,8,0,2,0,10,11,7,14,6,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step353905 : Forces 13 101 14 [1,4,8,0,2,0,10,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step406316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406317⟩, True.intro⟩, step406318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263768 : Forces 13 101 13 [1,4,8,0,2,0,10,11,7,0,6,3] [] Required := by
  refine advance 0 3 ?_ step353905
  decide +kernel

theorem step175745 : Forces 13 101 12 [1,4,8,0,2,0,10,11,7,0,6,3] [] Required := by
  refine advance 1 3 ?_ step263768
  decide +kernel

theorem step175746 : Forces 13 101 12 [1,4,8,0,2,0,10,0,7,11,6,3] [] Required := by
  refine priced 10000 [(1111,p 0x2a4a0e3c731468a41852082902),(4445,p 0x8420318c)] ?_
  decide +kernel

theorem step109052 : Forces 13 101 11 [1,4,8,0,2,0,10,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step175742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175743⟩, True.intro⟩, step175744⟩, True.intro⟩, step175745⟩, True.intro⟩, step175746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175747 : Forces 13 101 12 [1,4,8,0,2,0,0,10,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step175748 : Forces 13 101 12 [1,4,8,11,2,0,0,10,7,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175749 : Forces 13 101 12 [1,4,8,0,2,11,0,10,7,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406320 : Forces 13 101 15 [1,4,8,0,2,0,11,10,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406321 : Forces 13 101 15 [1,4,8,14,2,0,11,10,7,0,6,3] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step433133 : Forces 13 101 16 [1,4,8,0,2,14,11,10,7,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433134 : Forces 13 101 16 [1,4,8,15,2,14,11,10,7,0,6,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step433135 : Forces 13 101 16 [1,4,8,0,2,14,11,10,7,15,6,3] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step406322 : Forces 13 101 15 [1,4,8,0,2,14,11,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step433133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406323 : Forces 13 101 15 [1,4,8,0,2,0,11,10,7,14,6,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step353906 : Forces 13 101 14 [1,4,8,0,2,0,11,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step406320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406321⟩, True.intro⟩, step406322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263769 : Forces 13 101 13 [1,4,8,0,2,0,11,10,7,0,6,3] [] Required := by
  refine advance 0 3 ?_ step353906
  decide +kernel

theorem step175750 : Forces 13 101 12 [1,4,8,0,2,0,11,10,7,0,6,3] [] Required := by
  refine advance 1 3 ?_ step263769
  decide +kernel

theorem step175751 : Forces 13 101 12 [1,4,8,0,2,0,0,10,7,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step109053 : Forces 13 101 11 [1,4,8,0,2,0,0,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step175747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175748⟩, True.intro⟩, step175749⟩, step175750⟩, True.intro⟩, True.intro⟩, step175751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109054 : Forces 13 101 11 [1,4,8,0,2,0,0,0,7,10,6,3] [] Required := by
  refine priced 10003 [(145,p 0x5d33c731468c41852082902),(290,p 0x5d33c731468a41852082902),(145,p 0x4d13c731468a41852082902),(2319,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step56951 : Forces 13 101 10 [1,4,8,0,2,0,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step109049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109050⟩, True.intro⟩, step109051⟩, step109052⟩, step109053⟩, True.intro⟩, step109054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25890 : Forces 13 101 9 [1,4,8,0,2,0,0,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56951
  decide +kernel

theorem step25891 : Forces 13 101 9 [1,4,0,8,2,0,0,0,7,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0x32629265344831439882c518828c2),(555,p 0x32629255344831439882c518828c2),(1111,p 0xa52889e318c)] ?_
  decide +kernel

theorem step175752 : Forces 13 101 12 [1,4,0,0,2,8,0,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step263770 : Forces 13 101 13 [1,4,11,0,2,8,0,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step263771 : Forces 13 101 13 [1,4,11,12,2,8,0,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step353907 : Forces 13 101 14 [1,4,11,0,2,8,12,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353908 : Forces 13 101 14 [1,4,11,13,2,8,12,0,7,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step353909 : Forces 13 101 14 [1,4,11,0,2,8,12,13,7,0,6,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step353910 : Forces 13 101 14 [1,4,11,0,2,8,12,0,7,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step263772 : Forces 13 101 13 [1,4,11,0,2,8,12,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step353907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353909⟩, True.intro⟩, step353910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353911 : Forces 13 101 14 [1,4,11,0,2,8,0,12,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353912 : Forces 13 101 14 [1,4,11,13,2,8,0,12,7,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step406324 : Forces 13 101 15 [1,4,11,0,2,8,13,12,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406325 : Forces 13 101 15 [1,4,11,14,2,8,13,12,7,0,6,3] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step406326 : Forces 13 101 15 [1,4,11,0,2,8,13,12,7,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step353913 : Forces 13 101 14 [1,4,11,0,2,8,13,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step406324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353914 : Forces 13 101 14 [1,4,11,0,2,8,0,12,7,13,6,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step263773 : Forces 13 101 13 [1,4,11,0,2,8,0,12,7,0,6,3] [] Required := by
  refine splitGap ?_ step353911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353912⟩, True.intro⟩, True.intro⟩, step353913⟩, True.intro⟩, True.intro⟩, step353914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353915 : Forces 13 101 14 [1,4,11,0,2,8,0,0,7,12,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step353916 : Forces 13 101 14 [1,4,11,13,2,8,0,0,7,12,6,3] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step353917 : Forces 13 101 14 [1,4,11,0,2,8,13,0,7,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step406327 : Forces 13 101 15 [1,4,11,0,2,8,0,13,7,12,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406328 : Forces 13 101 15 [1,4,11,14,2,8,0,13,7,12,6,3] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step449339 : Forces 13 101 18 [1,4,11,0,2,8,14,13,7,12,6,3] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449340 : Forces 13 101 18 [1,4,11,17,2,8,14,13,7,12,6,3] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step444859 : Forces 13 101 17 [1,4,11,0,2,8,14,13,7,12,6,3] [] Required := by
  refine splitGap ?_ step449339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433136 : Forces 13 101 16 [1,4,11,0,2,8,14,13,7,12,6,3] [] Required := by
  refine advance 0 3 ?_ step444859
  decide +kernel

theorem step406329 : Forces 13 101 15 [1,4,11,0,2,8,14,13,7,12,6,3] [] Required := by
  refine advance 1 3 ?_ step433136
  decide +kernel

theorem step353918 : Forces 13 101 14 [1,4,11,0,2,8,0,13,7,12,6,3] [] Required := by
  refine splitGap ?_ step406327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406328⟩, True.intro⟩, True.intro⟩, step406329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263774 : Forces 13 101 13 [1,4,11,0,2,8,0,0,7,12,6,3] [] Required := by
  refine splitGap ?_ step353915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353916⟩, True.intro⟩, True.intro⟩, step353917⟩, step353918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175753 : Forces 13 101 12 [1,4,11,0,2,8,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step263770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263771⟩, True.intro⟩, True.intro⟩, step263772⟩, step263773⟩, True.intro⟩, step263774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175754 : Forces 13 101 12 [1,4,0,11,2,8,0,0,7,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730939439c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step263775 : Forces 13 101 13 [1,4,0,0,2,8,11,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step353919 : Forces 13 101 14 [1,4,12,0,2,8,11,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353920 : Forces 13 101 14 [1,4,12,13,2,8,11,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step406330 : Forces 13 101 15 [1,4,12,0,2,8,11,13,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406331 : Forces 13 101 15 [1,4,12,14,2,8,11,13,7,0,6,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step406332 : Forces 13 101 15 [1,4,12,0,2,8,11,13,7,14,6,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step353921 : Forces 13 101 14 [1,4,12,0,2,8,11,13,7,0,6,3] [] Required := by
  refine splitGap ?_ step406330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353922 : Forces 13 101 14 [1,4,12,0,2,8,11,0,7,13,6,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step263776 : Forces 13 101 13 [1,4,12,0,2,8,11,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step353919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353921⟩, True.intro⟩, step353922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353923 : Forces 13 101 14 [1,4,0,12,2,8,11,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353924 : Forces 13 101 14 [1,4,13,12,2,8,11,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step353925 : Forces 13 101 14 [1,4,0,12,2,8,11,13,7,0,6,3] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520528e34618828c2),(323,p 0x64c52452902c518828c2),(1290,p 0x5294)] ?_
  decide +kernel

theorem step353926 : Forces 13 101 14 [1,4,0,12,2,8,11,0,7,13,6,3] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step263777 : Forces 13 101 13 [1,4,0,12,2,8,11,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step353923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353925⟩, True.intro⟩, step353926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263778 : Forces 13 101 13 [1,4,0,0,2,8,11,12,7,0,6,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step263779 : Forces 13 101 13 [1,4,0,0,2,8,11,0,7,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step175755 : Forces 13 101 12 [1,4,0,0,2,8,11,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step263775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263776⟩, step263777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263778⟩, True.intro⟩, step263779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263780 : Forces 13 101 13 [1,4,0,0,2,8,0,11,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step353927 : Forces 13 101 14 [1,4,12,0,2,8,0,11,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353928 : Forces 13 101 14 [1,4,12,13,2,8,0,11,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c939841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step406333 : Forces 13 101 15 [1,4,12,0,2,8,13,11,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406334 : Forces 13 101 15 [1,4,12,14,2,8,13,11,7,0,6,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step406335 : Forces 13 101 15 [1,4,12,0,2,8,13,11,7,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step353929 : Forces 13 101 14 [1,4,12,0,2,8,13,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step406333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406336 : Forces 13 101 15 [1,4,12,0,2,8,0,11,7,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406337 : Forces 13 101 15 [1,4,12,14,2,8,0,11,7,13,6,3] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step406338 : Forces 13 101 15 [1,4,12,0,2,8,14,11,7,13,6,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step353930 : Forces 13 101 14 [1,4,12,0,2,8,0,11,7,13,6,3] [] Required := by
  refine splitGap ?_ step406336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406337⟩, True.intro⟩, True.intro⟩, step406338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263781 : Forces 13 101 13 [1,4,12,0,2,8,0,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step353927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353928⟩, True.intro⟩, True.intro⟩, step353929⟩, True.intro⟩, True.intro⟩, step353930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263782 : Forces 13 101 13 [1,4,0,12,2,8,0,11,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step353931 : Forces 13 101 14 [1,4,0,0,2,8,12,11,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353932 : Forces 13 101 14 [1,4,13,0,2,8,12,11,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step353933 : Forces 13 101 14 [1,4,0,13,2,8,12,11,7,0,6,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step353934 : Forces 13 101 14 [1,4,0,0,2,8,12,11,7,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step263783 : Forces 13 101 13 [1,4,0,0,2,8,12,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step353931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353932⟩, step353933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263784 : Forces 13 101 13 [1,4,0,0,2,8,0,11,7,12,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step175756 : Forces 13 101 12 [1,4,0,0,2,8,0,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step263780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263781⟩, step263782⟩, True.intro⟩, True.intro⟩, step263783⟩, True.intro⟩, True.intro⟩, step263784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263785 : Forces 13 101 13 [1,4,0,0,2,8,0,0,7,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step263786 : Forces 13 101 13 [1,4,12,0,2,8,0,0,7,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step353935 : Forces 13 101 14 [1,4,0,12,2,8,0,0,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step353936 : Forces 13 101 14 [1,4,13,12,2,8,0,0,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step353937 : Forces 13 101 14 [1,4,0,12,2,8,13,0,7,11,6,3] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step353938 : Forces 13 101 14 [1,4,0,12,2,8,0,13,7,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263787 : Forces 13 101 13 [1,4,0,12,2,8,0,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step353935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353937⟩, step353938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263788 : Forces 13 101 13 [1,4,0,0,2,8,12,0,7,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step353939 : Forces 13 101 14 [1,4,0,0,2,8,0,12,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353940 : Forces 13 101 14 [1,4,13,0,2,8,0,12,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step406339 : Forces 13 101 15 [1,4,0,13,2,8,0,12,7,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406340 : Forces 13 101 15 [1,4,14,13,2,8,0,12,7,11,6,3] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step406341 : Forces 13 101 15 [1,4,0,13,2,8,14,12,7,11,6,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step353941 : Forces 13 101 14 [1,4,0,13,2,8,0,12,7,11,6,3] [] Required := by
  refine splitGap ?_ step406339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353942 : Forces 13 101 14 [1,4,0,0,2,8,13,12,7,11,6,3] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step263789 : Forces 13 101 13 [1,4,0,0,2,8,0,12,7,11,6,3] [] Required := by
  refine splitGap ?_ step353939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353940⟩, step353941⟩, True.intro⟩, True.intro⟩, step353942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175757 : Forces 13 101 12 [1,4,0,0,2,8,0,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step263785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263786⟩, step263787⟩, True.intro⟩, True.intro⟩, step263788⟩, step263789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109055 : Forces 13 101 11 [1,4,0,0,2,8,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step175752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175753⟩, step175754⟩, True.intro⟩, True.intro⟩, step175755⟩, step175756⟩, True.intro⟩, step175757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56952 : Forces 13 101 10 [1,4,0,0,2,8,0,0,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step109055
  decide +kernel

theorem step25892 : Forces 13 101 9 [1,4,0,0,2,8,0,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56952
  decide +kernel

theorem step109056 : Forces 13 101 11 [1,4,0,0,2,0,8,0,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175758 : Forces 13 101 12 [1,4,10,0,2,0,8,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175759 : Forces 13 101 12 [1,4,10,11,2,0,8,0,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step263790 : Forces 13 101 13 [1,4,10,0,2,11,8,0,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263791 : Forces 13 101 13 [1,4,10,12,2,11,8,0,7,0,6,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step263792 : Forces 13 101 13 [1,4,10,0,2,11,8,12,7,0,6,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step263793 : Forces 13 101 13 [1,4,10,0,2,11,8,0,7,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step175760 : Forces 13 101 12 [1,4,10,0,2,11,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step263790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263792⟩, True.intro⟩, step263793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263794 : Forces 13 101 13 [1,4,10,0,2,0,8,11,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263795 : Forces 13 101 13 [1,4,10,12,2,0,8,11,7,0,6,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step263796 : Forces 13 101 13 [1,4,10,0,2,12,8,11,7,0,6,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step263797 : Forces 13 101 13 [1,4,10,0,2,0,8,11,7,12,6,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step175761 : Forces 13 101 12 [1,4,10,0,2,0,8,11,7,0,6,3] [] Required := by
  refine splitGap ?_ step263794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263795⟩, True.intro⟩, step263796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263798 : Forces 13 101 13 [1,4,10,0,2,0,8,0,7,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263799 : Forces 13 101 13 [1,4,10,12,2,0,8,0,7,11,6,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step263800 : Forces 13 101 13 [1,4,10,0,2,12,8,0,7,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step263801 : Forces 13 101 13 [1,4,10,0,2,0,8,12,7,11,6,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step175762 : Forces 13 101 12 [1,4,10,0,2,0,8,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step263798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263799⟩, True.intro⟩, step263800⟩, True.intro⟩, step263801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109057 : Forces 13 101 11 [1,4,10,0,2,0,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step175758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175759⟩, True.intro⟩, step175760⟩, True.intro⟩, step175761⟩, True.intro⟩, step175762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175763 : Forces 13 101 12 [1,4,0,10,2,0,8,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step175764 : Forces 13 101 12 [1,4,11,10,2,0,8,0,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step406342 : Forces 13 101 15 [1,4,0,10,2,11,8,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406343 : Forces 13 101 15 [1,4,14,10,2,11,8,0,7,0,6,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step406344 : Forces 13 101 15 [1,4,0,10,2,11,8,14,7,0,6,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step406345 : Forces 13 101 15 [1,4,0,10,2,11,8,0,7,14,6,3] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step353943 : Forces 13 101 14 [1,4,0,10,2,11,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step406342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406344⟩, True.intro⟩, step406345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263802 : Forces 13 101 13 [1,4,0,10,2,11,8,0,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step353943
  decide +kernel

theorem step175765 : Forces 13 101 12 [1,4,0,10,2,11,8,0,7,0,6,3] [] Required := by
  refine advance 3 5 ?_ step263802
  decide +kernel

theorem step175766 : Forces 13 101 12 [1,4,0,10,2,0,8,11,7,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(263,p 0xc98a48c520528e44831439882c518828c2),(264,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step353944 : Forces 13 101 14 [1,4,0,10,2,0,8,0,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step353945 : Forces 13 101 14 [1,4,13,10,2,0,8,0,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step406346 : Forces 13 101 15 [1,4,0,10,2,13,8,0,7,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step406347 : Forces 13 101 15 [1,4,14,10,2,13,8,0,7,11,6,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step406348 : Forces 13 101 15 [1,4,0,10,2,13,8,14,7,11,6,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step353946 : Forces 13 101 14 [1,4,0,10,2,13,8,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step406346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353947 : Forces 13 101 14 [1,4,0,10,2,0,8,13,7,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263803 : Forces 13 101 13 [1,4,0,10,2,0,8,0,7,11,6,3] [] Required := by
  refine splitGap ?_ step353944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353945⟩, True.intro⟩, True.intro⟩, step353946⟩, True.intro⟩, step353947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175767 : Forces 13 101 12 [1,4,0,10,2,0,8,0,7,11,6,3] [] Required := by
  refine advance 3 5 ?_ step263803
  decide +kernel

theorem step109058 : Forces 13 101 11 [1,4,0,10,2,0,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step175763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175764⟩, True.intro⟩, True.intro⟩, step175765⟩, True.intro⟩, step175766⟩, True.intro⟩, step175767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175768 : Forces 13 101 12 [1,4,0,0,2,10,8,0,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step353948 : Forces 13 101 14 [1,4,11,0,2,10,8,0,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353949 : Forces 13 101 14 [1,4,11,13,2,10,8,0,7,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step353950 : Forces 13 101 14 [1,4,11,0,2,10,8,13,7,0,6,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step353951 : Forces 13 101 14 [1,4,11,0,2,10,8,0,7,13,6,3] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step263804 : Forces 13 101 13 [1,4,11,0,2,10,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step353948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353950⟩, True.intro⟩, step353951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175769 : Forces 13 101 12 [1,4,11,0,2,10,8,0,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step263804
  decide +kernel

theorem step406349 : Forces 13 101 15 [1,4,0,11,2,10,8,0,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406350 : Forces 13 101 15 [1,4,14,11,2,10,8,0,7,0,6,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step406351 : Forces 13 101 15 [1,4,0,11,2,10,8,14,7,0,6,3] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520528e3c618830c2)] ?_
  decide +kernel

theorem step406352 : Forces 13 101 15 [1,4,0,11,2,10,8,0,7,14,6,3] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step353952 : Forces 13 101 14 [1,4,0,11,2,10,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step406349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406351⟩, True.intro⟩, step406352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263805 : Forces 13 101 13 [1,4,0,11,2,10,8,0,7,0,6,3] [] Required := by
  refine advance 3 5 ?_ step353952
  decide +kernel

theorem step175770 : Forces 13 101 12 [1,4,0,11,2,10,8,0,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step263805
  decide +kernel

theorem step175771 : Forces 13 101 12 [1,4,0,0,2,10,8,11,7,0,6,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step175772 : Forces 13 101 12 [1,4,0,0,2,10,8,0,7,11,6,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step109059 : Forces 13 101 11 [1,4,0,0,2,10,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step175768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175769⟩, step175770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175771⟩, True.intro⟩, step175772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175773 : Forces 13 101 12 [1,4,0,0,2,0,8,10,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step263806 : Forces 13 101 13 [1,4,11,0,2,0,8,10,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263807 : Forces 13 101 13 [1,4,11,12,2,0,8,10,7,0,6,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step353953 : Forces 13 101 14 [1,4,11,0,2,12,8,10,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step353954 : Forces 13 101 14 [1,4,11,13,2,12,8,10,7,0,6,3] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step353955 : Forces 13 101 14 [1,4,11,0,2,12,8,10,7,13,6,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step263808 : Forces 13 101 13 [1,4,11,0,2,12,8,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step353953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263809 : Forces 13 101 13 [1,4,11,0,2,0,8,10,7,12,6,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step175774 : Forces 13 101 12 [1,4,11,0,2,0,8,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step263806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263807⟩, True.intro⟩, step263808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175775 : Forces 13 101 12 [1,4,0,11,2,0,8,10,7,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(263,p 0xc98a48c520528e44831439882c518828c2),(264,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step263810 : Forces 13 101 13 [1,4,0,0,2,11,8,10,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step263811 : Forces 13 101 13 [1,4,12,0,2,11,8,10,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step263812 : Forces 13 101 13 [1,4,0,12,2,11,8,10,7,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step263813 : Forces 13 101 13 [1,4,0,0,2,11,8,10,7,12,6,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step175776 : Forces 13 101 12 [1,4,0,0,2,11,8,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step263810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263811⟩, step263812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175777 : Forces 13 101 12 [1,4,0,0,2,0,8,10,7,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step109060 : Forces 13 101 11 [1,4,0,0,2,0,8,10,7,0,6,3] [] Required := by
  refine splitGap ?_ step175773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175774⟩, step175775⟩, True.intro⟩, step175776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175778 : Forces 13 101 12 [1,4,0,0,2,0,8,0,7,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175779 : Forces 13 101 12 [1,4,11,0,2,0,8,0,7,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263814 : Forces 13 101 13 [1,4,0,11,2,0,8,0,7,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263815 : Forces 13 101 13 [1,4,12,11,2,0,8,0,7,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263816 : Forces 13 101 13 [1,4,0,11,2,12,8,0,7,10,6,3] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step263817 : Forces 13 101 13 [1,4,0,11,2,0,8,12,7,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175780 : Forces 13 101 12 [1,4,0,11,2,0,8,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step263814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263815⟩, True.intro⟩, True.intro⟩, step263816⟩, True.intro⟩, step263817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175781 : Forces 13 101 12 [1,4,0,0,2,11,8,0,7,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step175782 : Forces 13 101 12 [1,4,0,0,2,0,8,11,7,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step109061 : Forces 13 101 11 [1,4,0,0,2,0,8,0,7,10,6,3] [] Required := by
  refine splitGap ?_ step175778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175779⟩, step175780⟩, True.intro⟩, step175781⟩, True.intro⟩, step175782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56953 : Forces 13 101 10 [1,4,0,0,2,0,8,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step109056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109057⟩, step109058⟩, True.intro⟩, step109059⟩, True.intro⟩, step109060⟩, True.intro⟩, step109061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25893 : Forces 13 101 9 [1,4,0,0,2,0,8,0,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56953
  decide +kernel

theorem step109062 : Forces 13 101 11 [1,4,0,0,2,0,0,8,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step109063 : Forces 13 101 11 [1,4,10,0,2,0,0,8,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step109064 : Forces 13 101 11 [1,4,0,10,2,0,0,8,7,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step175783 : Forces 13 101 12 [1,4,0,0,2,10,0,8,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step175784 : Forces 13 101 12 [1,4,11,0,2,10,0,8,7,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step175785 : Forces 13 101 12 [1,4,0,11,2,10,0,8,7,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step353956 : Forces 13 101 14 [1,4,0,0,2,10,11,8,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406353 : Forces 13 101 15 [1,4,13,0,2,10,11,8,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406354 : Forces 13 101 15 [1,4,13,14,2,10,11,8,7,0,6,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step406355 : Forces 13 101 15 [1,4,13,0,2,10,11,8,7,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step353957 : Forces 13 101 14 [1,4,13,0,2,10,11,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step406353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353958 : Forces 13 101 14 [1,4,0,13,2,10,11,8,7,0,6,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step353959 : Forces 13 101 14 [1,4,0,0,2,10,11,8,7,13,6,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step263818 : Forces 13 101 13 [1,4,0,0,2,10,11,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step353956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353957⟩, step353958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175786 : Forces 13 101 12 [1,4,0,0,2,10,11,8,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step263818
  decide +kernel

theorem step353960 : Forces 13 101 14 [1,4,0,0,2,10,0,8,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353961 : Forces 13 101 14 [1,4,13,0,2,10,0,8,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step353962 : Forces 13 101 14 [1,4,0,13,2,10,0,8,7,11,6,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step353963 : Forces 13 101 14 [1,4,0,0,2,10,13,8,7,11,6,3] [] Required := by
  refine priced 4 [(1,p 0xd24318818c2)] ?_
  decide +kernel

theorem step263819 : Forces 13 101 13 [1,4,0,0,2,10,0,8,7,11,6,3] [] Required := by
  refine splitGap ?_ step353960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353961⟩, step353962⟩, True.intro⟩, True.intro⟩, step353963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175787 : Forces 13 101 12 [1,4,0,0,2,10,0,8,7,11,6,3] [] Required := by
  refine advance 4 6 ?_ step263819
  decide +kernel

theorem step109065 : Forces 13 101 11 [1,4,0,0,2,10,0,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step175783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175784⟩, step175785⟩, True.intro⟩, True.intro⟩, step175786⟩, True.intro⟩, True.intro⟩, step175787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175788 : Forces 13 101 12 [1,4,0,0,2,0,10,8,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step175789 : Forces 13 101 12 [1,4,11,0,2,0,10,8,7,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step175790 : Forces 13 101 12 [1,4,0,11,2,0,10,8,7,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(263,p 0xc98a48c520528e44831439882c518828c2),(264,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step263820 : Forces 13 101 13 [1,4,0,0,2,11,10,8,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406356 : Forces 13 101 15 [1,4,12,0,2,11,10,8,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406357 : Forces 13 101 15 [1,4,12,14,2,11,10,8,7,0,6,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step406358 : Forces 13 101 15 [1,4,12,0,2,11,10,8,7,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step353964 : Forces 13 101 14 [1,4,12,0,2,11,10,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step406356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263821 : Forces 13 101 13 [1,4,12,0,2,11,10,8,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step353964
  decide +kernel

theorem step263822 : Forces 13 101 13 [1,4,0,12,2,11,10,8,7,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step263823 : Forces 13 101 13 [1,4,0,0,2,11,10,8,7,12,6,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step175791 : Forces 13 101 12 [1,4,0,0,2,11,10,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step263820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263821⟩, step263822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175792 : Forces 13 101 12 [1,4,0,0,2,0,10,8,7,11,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step109066 : Forces 13 101 11 [1,4,0,0,2,0,10,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step175788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175789⟩, step175790⟩, True.intro⟩, step175791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175793 : Forces 13 101 12 [1,4,0,0,2,0,0,8,7,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step175794 : Forces 13 101 12 [1,4,11,0,2,0,0,8,7,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step175795 : Forces 13 101 12 [1,4,0,11,2,0,0,8,7,10,6,3] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step263824 : Forces 13 101 13 [1,4,0,0,2,11,0,8,7,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step263825 : Forces 13 101 13 [1,4,12,0,2,11,0,8,7,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263826 : Forces 13 101 13 [1,4,0,12,2,11,0,8,7,10,6,3] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step263827 : Forces 13 101 13 [1,4,0,0,2,11,12,8,7,10,6,3] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step175796 : Forces 13 101 12 [1,4,0,0,2,11,0,8,7,10,6,3] [] Required := by
  refine splitGap ?_ step263824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263825⟩, step263826⟩, True.intro⟩, True.intro⟩, step263827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175797 : Forces 13 101 12 [1,4,0,0,2,0,11,8,7,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step109067 : Forces 13 101 11 [1,4,0,0,2,0,0,8,7,10,6,3] [] Required := by
  refine splitGap ?_ step175793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175794⟩, step175795⟩, True.intro⟩, step175796⟩, step175797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56954 : Forces 13 101 10 [1,4,0,0,2,0,0,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step109062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109063⟩, step109064⟩, True.intro⟩, step109065⟩, step109066⟩, True.intro⟩, True.intro⟩, step109067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25894 : Forces 13 101 9 [1,4,0,0,2,0,0,8,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56954
  decide +kernel

theorem step109068 : Forces 13 101 11 [1,4,0,0,2,0,0,0,7,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step109069 : Forces 13 101 11 [1,4,10,0,2,0,0,0,7,8,6,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109070 : Forces 13 101 11 [1,4,0,10,2,0,0,0,7,8,6,3] [] Required := by
  refine priced 9999 [(444,p 0x65544831439882c518828c2),(667,p 0x5d344731439882c518828c2),(889,p 0x2279a318a)] ?_
  decide +kernel

theorem step109071 : Forces 13 101 11 [1,4,0,0,2,10,0,0,7,8,6,3] [] Required := by
  refine priced 9998 [(526,p 0x65320e610728f34518828c2),(1053,p 0x4d11ce60e728d1c318818c2),(526,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step175798 : Forces 13 101 12 [1,4,0,0,2,0,10,0,7,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175799 : Forces 13 101 12 [1,4,11,0,2,0,10,0,7,8,6,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step175800 : Forces 13 101 12 [1,4,0,11,2,0,10,0,7,8,6,3] [] Required := by
  refine priced 10000 [(755,p 0x32520e44831439882c518828c2),(188,p 0x2a4a0e3c731431882c518828c2),(1510,p 0x421034631418c6)] ?_
  decide +kernel

theorem step175801 : Forces 13 101 12 [1,4,0,0,2,11,10,0,7,8,6,3] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step175802 : Forces 13 101 12 [1,4,0,0,2,0,10,11,7,8,6,3] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step109072 : Forces 13 101 11 [1,4,0,0,2,0,10,0,7,8,6,3] [] Required := by
  refine splitGap ?_ step175798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175799⟩, step175800⟩, True.intro⟩, step175801⟩, True.intro⟩, step175802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109073 : Forces 13 101 11 [1,4,0,0,2,0,0,10,7,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56955 : Forces 13 101 10 [1,4,0,0,2,0,0,0,7,8,6,3] [] Required := by
  refine splitGap ?_ step109068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109069⟩, step109070⟩, True.intro⟩, step109071⟩, step109072⟩, step109073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25895 : Forces 13 101 9 [1,4,0,0,2,0,0,0,7,8,6,3] [] Required := by
  refine advance 10 12 ?_ step56955
  decide +kernel

theorem step11711 : Forces 13 101 8 [1,4,0,0,2,0,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step25889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25890⟩, step25891⟩, True.intro⟩, step25892⟩, step25893⟩, step25894⟩, True.intro⟩, step25895⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9749 : Forces 13 101 7 [3,4,0,0,1,0,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step9750 : Forces 13 101 7 [3,4,6,0,1,0,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0xcb2c98941544831468c41852082902),(208,p 0xcb2c98941344831468c41852082902),(417,p 0xcb2c94941344831468a41852082902),(1041,p 0x195494a489a318a),(209,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step9751 : Forces 13 101 7 [3,4,0,6,1,0,0,5,0,0,0,2] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9752 : Forces 13 101 7 [3,4,0,0,1,6,0,5,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step48401 : Forces 13 101 9 [3,4,0,0,1,0,6,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step48402 : Forces 13 101 9 [3,4,8,0,1,0,6,5,0,0,0,2] [] Required := by
  refine priced 9999 [(571,p 0x65964c4a0524e4c931478c41852082902),(286,p 0x6595ca4a04a4e44831468a41852082902),(286,p 0x19655292812939120c5162906),(1143,p 0x325294)] ?_
  decide +kernel

theorem step48403 : Forces 13 101 9 [3,4,0,8,1,0,6,5,0,0,0,2] [] Required := by
  refine priced 10003 [(118,p 0x65964c4a04a4e4c831441883c618830c2),(823,p 0x65964c4a04a4e4c831439882c518828c2),(118,p 0x65954a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step48404 : Forces 13 101 9 [3,4,0,0,1,8,6,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb26250252712930f2c518828c2),(1,p 0x19659252812938d24418820c2),(1,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step48405 : Forces 13 101 9 [3,4,0,0,1,0,6,5,8,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step48406 : Forces 13 101 9 [3,4,0,0,1,0,6,5,0,8,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98940a49c890628f2c518828c2),(834,p 0x3262d44c94a078e628b1c318818c2)] ?_
  decide +kernel

theorem step98842 : Forces 13 101 10 [3,4,0,0,1,0,6,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step348357 : Forces 13 101 13 [3,4,9,0,1,0,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step348358 : Forces 13 101 13 [3,4,9,12,1,0,6,5,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step348359 : Forces 13 101 13 [3,4,9,0,1,12,6,5,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step348360 : Forces 13 101 13 [3,4,9,0,1,0,6,5,12,0,8,2] [] Required := by
  refine priced 9998 [(76,p 0xc98a48c520628e54a31499041882084102),(687,p 0xc98a48c5205a8e4c931478a41852082902),(153,p 0x64c52462904c831478a41852082902)] ?_
  decide +kernel

theorem step431859 : Forces 13 101 15 [3,4,9,0,1,0,6,5,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step431860 : Forces 13 101 15 [3,4,9,14,1,0,6,5,0,12,8,2] [] Required := by
  refine priced 20 [(2,p 0xc98940a49c89062873103186),(1,p 0x1a318a)] ?_
  decide +kernel

theorem step431861 : Forces 13 101 15 [3,4,9,0,1,14,6,5,0,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step431862 : Forces 13 101 15 [3,4,9,0,1,0,6,5,14,12,8,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step403420 : Forces 13 101 14 [3,4,9,0,1,0,6,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step431859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431860⟩, True.intro⟩, step431861⟩, True.intro⟩, True.intro⟩, step431862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348361 : Forces 13 101 13 [3,4,9,0,1,0,6,5,0,12,8,2] [] Required := by
  refine advance 1 3 ?_ step403420
  decide +kernel

theorem step252137 : Forces 13 101 12 [3,4,9,0,1,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step348357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348358⟩, True.intro⟩, step348359⟩, True.intro⟩, True.intro⟩, step348360⟩, step348361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164923 : Forces 13 101 11 [3,4,9,0,1,0,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step252137
  decide +kernel

theorem step98843 : Forces 13 101 10 [3,4,9,0,1,0,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step164923
  decide +kernel

theorem step98844 : Forces 13 101 10 [3,4,0,9,1,0,6,5,0,0,8,2] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98845 : Forces 13 101 10 [3,4,0,0,1,9,6,5,0,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98846 : Forces 13 101 10 [3,4,0,0,1,0,6,5,9,0,8,2] [] Required := by
  refine priced 10000 [(294,p 0x19314918a40b51c992628f34518828c2),(147,p 0x19314918a40a51c890628f2c518828c2),(147,p 0xc98a48b520890628f2c518828c2),(294,p 0xc98a48b520890628d2c518828c2),(589,p 0xc52878e628b1c318818c2)] ?_
  decide +kernel

theorem step98847 : Forces 13 101 10 [3,4,0,0,1,0,6,5,0,9,8,2] [] Required := by
  refine priced 10000 [(625,p 0xc98940b49c992629134518828c2),(208,p 0xc94940a49c890628f2c518828c2),(209,p 0x94a478e628b1c318818c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step48407 : Forces 13 101 9 [3,4,0,0,1,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step98842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98843⟩, step98844⟩, True.intro⟩, step98845⟩, True.intro⟩, True.intro⟩, step98846⟩, step98847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21189 : Forces 13 101 8 [3,4,0,0,1,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step48401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48402⟩, step48403⟩, True.intro⟩, step48404⟩, True.intro⟩, True.intro⟩, step48405⟩, step48406⟩, step48407⟩, True.intro⟩
  decide +kernel

theorem step9753 : Forces 13 101 7 [3,4,0,0,1,0,6,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step21189
  decide +kernel

theorem step9754 : Forces 13 101 7 [3,4,0,0,1,0,0,5,6,0,0,2] [] Required := by
  refine priced 10001 [(119,p 0xcb26292314832a92629334618830c2),(60,p 0xcb2629231482a992628f34618830c2),(758,p 0xcb2629231482a990628d2c518828c2),(90,p 0x65729492688c628b24418820c2),(163,p 0xc5ac78c63091c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step48408 : Forces 13 101 9 [3,4,0,0,1,0,0,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step48409 : Forces 13 101 9 [3,4,8,0,1,0,0,5,0,6,0,2] [] Required := by
  refine priced 10001 [(199,p 0x64c5a8c9894154c931478c41862083102),(132,p 0x64c5a8c98941544831468c41852082902),(397,p 0x64c5a8c96941544831468a41852082902),(133,p 0x64c5a8c96941344831468a41852082902),(662,p 0x64c5a899294113c63142908),(331,p 0xc96b5094a489a318a)] ?_
  decide +kernel

theorem step48410 : Forces 13 101 9 [3,4,0,8,1,0,0,5,0,6,0,2] [] Required := by
  refine priced 84 [(1,p 0x64c5a8c9894134c8314418834618830c2),(7,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8a94941144831439882c518828c2)] ?_
  decide +kernel

theorem step48411 : Forces 13 101 9 [3,4,0,0,1,8,0,5,0,6,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8c98941728e61472913c618830c2),(208,p 0x64c5a8c98941524e612729134618830c2),(417,p 0xc98b515252810738b1c318818c2),(833,p 0xc5ac18c6),(1250,p 0x5ad6)] ?_
  decide +kernel

theorem step48412 : Forces 13 101 9 [3,4,0,0,1,0,8,5,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98940a49c890628f2c518828c2),(834,p 0x3262d44c94a078e628b1c318818c2)] ?_
  decide +kernel

theorem step48413 : Forces 13 101 9 [3,4,0,0,1,0,0,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step98848 : Forces 13 101 10 [3,4,0,0,1,0,0,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step98849 : Forces 13 101 10 [3,4,9,0,1,0,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step98850 : Forces 13 101 10 [3,4,0,9,1,0,0,5,0,6,8,2] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98851 : Forces 13 101 10 [3,4,0,0,1,9,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98852 : Forces 13 101 10 [3,4,0,0,1,0,9,5,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step98853 : Forces 13 101 10 [3,4,0,0,1,0,0,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step48414 : Forces 13 101 9 [3,4,0,0,1,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step98848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98849⟩, step98850⟩, True.intro⟩, step98851⟩, step98852⟩, True.intro⟩, step98853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21190 : Forces 13 101 8 [3,4,0,0,1,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step48408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48409⟩, step48410⟩, True.intro⟩, step48411⟩, step48412⟩, True.intro⟩, step48413⟩, True.intro⟩, step48414⟩, True.intro⟩
  decide +kernel

theorem step9755 : Forces 13 101 7 [3,4,0,0,1,0,0,5,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step21190
  decide +kernel

theorem step98854 : Forces 13 101 10 [3,4,0,0,1,0,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164924 : Forces 13 101 11 [3,4,9,0,1,0,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step164925 : Forces 13 101 11 [3,4,9,10,1,0,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step348362 : Forces 13 101 13 [3,4,9,0,1,10,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348363 : Forces 13 101 13 [3,4,9,12,1,10,0,5,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step348364 : Forces 13 101 13 [3,4,9,0,1,10,12,5,0,0,6,2] [] Required := by
  refine priced 10006 [(455,p 0xcb26250292712930949488c41862083102),(1818,p 0x194c94a02908),(909,p 0x4a52)] ?_
  decide +kernel

theorem step348365 : Forces 13 101 13 [3,4,9,0,1,10,0,5,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step348366 : Forces 13 101 13 [3,4,9,0,1,10,0,5,0,12,6,2] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step252138 : Forces 13 101 12 [3,4,9,0,1,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step348362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348363⟩, True.intro⟩, True.intro⟩, step348364⟩, True.intro⟩, step348365⟩, step348366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164926 : Forces 13 101 11 [3,4,9,0,1,10,0,5,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step252138
  decide +kernel

theorem step252139 : Forces 13 101 12 [3,4,9,0,1,0,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252140 : Forces 13 101 12 [3,4,9,11,1,0,10,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252141 : Forces 13 101 12 [3,4,9,0,1,11,10,5,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step252142 : Forces 13 101 12 [3,4,9,0,1,0,10,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step252143 : Forces 13 101 12 [3,4,9,0,1,0,10,5,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step164927 : Forces 13 101 11 [3,4,9,0,1,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step252139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252140⟩, True.intro⟩, step252141⟩, True.intro⟩, True.intro⟩, step252142⟩, step252143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164928 : Forces 13 101 11 [3,4,9,0,1,0,0,5,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step164929 : Forces 13 101 11 [3,4,9,0,1,0,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step98855 : Forces 13 101 10 [3,4,9,0,1,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step164924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164925⟩, True.intro⟩, step164926⟩, step164927⟩, True.intro⟩, step164928⟩, step164929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98856 : Forces 13 101 10 [3,4,0,9,1,0,0,5,0,0,6,2] [] Required := by
  refine priced 28 [(1,p 0x32c9894134c8314418834518828c2),(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step252144 : Forces 13 101 12 [3,4,0,0,1,9,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348367 : Forces 13 101 13 [3,4,11,0,1,9,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348368 : Forces 13 101 13 [3,4,11,12,1,9,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348369 : Forces 13 101 13 [3,4,11,0,1,9,12,5,0,0,6,2] [] Required := by
  refine priced 10006 [(455,p 0xcb26250292712930949488c41862083102),(1818,p 0x194c94a02908),(909,p 0x4a52)] ?_
  decide +kernel

theorem step348370 : Forces 13 101 13 [3,4,11,0,1,9,0,5,12,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939478c41862082902),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step348371 : Forces 13 101 13 [3,4,11,0,1,9,0,5,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step252145 : Forces 13 101 12 [3,4,11,0,1,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step348367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348368⟩, True.intro⟩, True.intro⟩, step348369⟩, True.intro⟩, step348370⟩, step348371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252146 : Forces 13 101 12 [3,4,0,11,1,9,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(533,p 0x1964c4a0a94730939441c834618830c2),(267,p 0x1964c4a0992730839439c834618830c2),(133,p 0xcaa4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step252147 : Forces 13 101 12 [3,4,0,0,1,9,11,5,0,0,6,2] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a0624e292612929134618828c2),(362,p 0x1964c4a0524e252612929134618828c2),(120,p 0x1964c4a0524e25261292912c518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step252148 : Forces 13 101 12 [3,4,0,0,1,9,0,5,11,0,6,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a41724e612728f34618828c2),(435,p 0x19314918a41524e612728f34518828c2),(869,p 0xa52818c6)] ?_
  decide +kernel

theorem step348372 : Forces 13 101 13 [3,4,0,0,1,9,0,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348373 : Forces 13 101 13 [3,4,12,0,1,9,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step348374 : Forces 13 101 13 [3,4,0,12,1,9,0,5,0,11,6,2] [] Required := by
  refine priced 125 [(8,p 0x64c4a0a94730939441c834618830c2),(2,p 0x64c4a0990730839439c834618830c2),(1,p 0x2a4a5044839839ca24418818c2)] ?_
  decide +kernel

theorem step348375 : Forces 13 101 13 [3,4,0,0,1,9,12,5,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step348376 : Forces 13 101 13 [3,4,0,0,1,9,0,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step252149 : Forces 13 101 12 [3,4,0,0,1,9,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step348372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348373⟩, step348374⟩, True.intro⟩, True.intro⟩, step348375⟩, True.intro⟩, step348376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164930 : Forces 13 101 11 [3,4,0,0,1,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step252144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252145⟩, step252146⟩, True.intro⟩, True.intro⟩, step252147⟩, True.intro⟩, step252148⟩, step252149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98857 : Forces 13 101 10 [3,4,0,0,1,9,0,5,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step164930
  decide +kernel

theorem step164931 : Forces 13 101 11 [3,4,0,0,1,0,9,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164932 : Forces 13 101 11 [3,4,10,0,1,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step164933 : Forces 13 101 11 [3,4,0,10,1,0,9,5,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a05a4e4c8314418834618828c2),(435,p 0x1964c4a04a4e44831439882c518828c2),(434,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step164934 : Forces 13 101 11 [3,4,0,0,1,10,9,5,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164935 : Forces 13 101 11 [3,4,0,0,1,0,9,5,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step252150 : Forces 13 101 12 [3,4,0,0,1,0,9,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252151 : Forces 13 101 12 [3,4,11,0,1,0,9,5,0,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step252152 : Forces 13 101 12 [3,4,0,11,1,0,9,5,0,10,6,2] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e44831441882c518828c2),(527,p 0x64b4a04a4e44831439882c518828c2),(526,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step252153 : Forces 13 101 12 [3,4,0,0,1,11,9,5,0,10,6,2] [] Required := by
  refine priced 9997 [(120,p 0x64c4a0624e292612929134618828c2),(362,p 0x64c4a0524e252612929134618828c2),(120,p 0x64c4a0524e25261292912c518828c2),(1205,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step252154 : Forces 13 101 12 [3,4,0,0,1,0,9,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step164936 : Forces 13 101 11 [3,4,0,0,1,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step252150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252151⟩, step252152⟩, True.intro⟩, step252153⟩, True.intro⟩, True.intro⟩, step252154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98858 : Forces 13 101 10 [3,4,0,0,1,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step164931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164932⟩, step164933⟩, True.intro⟩, step164934⟩, True.intro⟩, True.intro⟩, step164935⟩, step164936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98859 : Forces 13 101 10 [3,4,0,0,1,0,0,5,9,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step164937 : Forces 13 101 11 [3,4,0,0,1,0,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164938 : Forces 13 101 11 [3,4,10,0,1,0,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step164939 : Forces 13 101 11 [3,4,0,10,1,0,0,5,0,9,6,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step348377 : Forces 13 101 13 [3,4,0,0,1,10,0,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348378 : Forces 13 101 13 [3,4,12,0,1,10,0,5,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step348379 : Forces 13 101 13 [3,4,0,12,1,10,0,5,0,9,6,2] [] Required := by
  refine priced 10002 [(222,p 0x64c4a0a92730939441c834618830c2),(445,p 0x64c4a0a92730939441c834618828c2),(222,p 0x64c4a0990730839441c834618828c2)] ?_
  decide +kernel

theorem step348380 : Forces 13 101 13 [3,4,0,0,1,10,12,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step348381 : Forces 13 101 13 [3,4,0,0,1,10,0,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step252155 : Forces 13 101 12 [3,4,0,0,1,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step348377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348378⟩, step348379⟩, True.intro⟩, True.intro⟩, step348380⟩, True.intro⟩, step348381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164940 : Forces 13 101 11 [3,4,0,0,1,10,0,5,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step252155
  decide +kernel

theorem step164941 : Forces 13 101 11 [3,4,0,0,1,0,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step164942 : Forces 13 101 11 [3,4,0,0,1,0,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step98860 : Forces 13 101 10 [3,4,0,0,1,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step164937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164938⟩, step164939⟩, True.intro⟩, step164940⟩, step164941⟩, True.intro⟩, step164942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48415 : Forces 13 101 9 [3,4,0,0,1,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step98854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98855⟩, step98856⟩, True.intro⟩, step98857⟩, step98858⟩, True.intro⟩, step98859⟩, step98860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21191 : Forces 13 101 8 [3,4,0,0,1,0,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48415
  decide +kernel

theorem step9756 : Forces 13 101 7 [3,4,0,0,1,0,0,5,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step21191
  decide +kernel

theorem step3825 : Forces 13 101 6 [3,4,0,0,1,0,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step9749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9750⟩, step9751⟩, True.intro⟩, step9752⟩, step9753⟩, True.intro⟩, step9754⟩, step9755⟩, step9756⟩, True.intro⟩
  decide +kernel

end Pure13L101

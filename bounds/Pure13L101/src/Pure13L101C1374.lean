import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39211 : Forces 13 101 9 [1,5,7,0,4,0,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step39212 : Forces 13 101 9 [1,5,7,8,4,0,0,3,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step39213 : Forces 13 101 9 [1,5,7,0,4,8,0,3,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step81917 : Forces 13 101 10 [1,5,7,0,4,0,8,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step81918 : Forces 13 101 10 [1,5,7,9,4,0,8,3,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step81919 : Forces 13 101 10 [1,5,7,0,4,9,8,3,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step81920 : Forces 13 101 10 [1,5,7,0,4,0,8,3,9,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step142713 : Forces 13 101 11 [1,5,7,0,4,0,8,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step142714 : Forces 13 101 11 [1,5,7,10,4,0,8,3,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step142715 : Forces 13 101 11 [1,5,7,0,4,10,8,3,0,9,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step142716 : Forces 13 101 11 [1,5,7,0,4,0,8,3,10,9,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step142717 : Forces 13 101 11 [1,5,7,0,4,0,8,3,0,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step81921 : Forces 13 101 10 [1,5,7,0,4,0,8,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step142713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142714⟩, True.intro⟩, step142715⟩, True.intro⟩, True.intro⟩, step142716⟩, True.intro⟩, step142717⟩, True.intro⟩
  decide +kernel

theorem step81922 : Forces 13 101 10 [1,5,7,0,4,0,8,3,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39214 : Forces 13 101 9 [1,5,7,0,4,0,8,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81918⟩, True.intro⟩, step81919⟩, True.intro⟩, True.intro⟩, step81920⟩, step81921⟩, step81922⟩, True.intro⟩
  decide +kernel

theorem step39215 : Forces 13 101 9 [1,5,7,0,4,0,0,3,8,0,0,2] [] Required := by
  refine priced 10003 [(256,p 0x659314918a4154c931468c41862083102),(513,p 0x659314918a4154c931468a41852082902),(257,p 0x659314918a4134c931468a41852082902)] ?_
  decide +kernel

theorem step81923 : Forces 13 101 10 [1,5,7,0,4,0,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step81924 : Forces 13 101 10 [1,5,7,9,4,0,0,3,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step81925 : Forces 13 101 10 [1,5,7,0,4,9,0,3,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step81926 : Forces 13 101 10 [1,5,7,0,4,0,9,3,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step81927 : Forces 13 101 10 [1,5,7,0,4,0,0,3,9,8,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step142718 : Forces 13 101 11 [1,5,7,0,4,0,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831478a41852082902),(1,p 0xc92941344731468841842082102),(1,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step142719 : Forces 13 101 11 [1,5,7,10,4,0,0,3,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step440291 : Forces 13 101 16 [1,5,7,0,4,10,0,3,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440292 : Forces 13 101 16 [1,5,7,15,4,10,0,3,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step447703 : Forces 13 101 17 [1,5,7,0,4,10,15,3,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447704 : Forces 13 101 17 [1,5,7,16,4,10,15,3,0,8,9,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step447705 : Forces 13 101 17 [1,5,7,0,4,10,15,3,16,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step440293 : Forces 13 101 16 [1,5,7,0,4,10,15,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step447703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440294 : Forces 13 101 16 [1,5,7,0,4,10,0,3,15,8,9,2] [] Required := by
  refine priced 9999 [(769,p 0x990730839468c41852082902),(2308,p 0x839c2108)] ?_
  decide +kernel

theorem step422373 : Forces 13 101 15 [1,5,7,0,4,10,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step440291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440292⟩, True.intro⟩, True.intro⟩, step440293⟩, True.intro⟩, step440294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384612 : Forces 13 101 14 [1,5,7,0,4,10,0,3,0,8,9,2] [] Required := by
  refine advance 4 6 ?_ step422373
  decide +kernel

theorem step314100 : Forces 13 101 13 [1,5,7,0,4,10,0,3,0,8,9,2] [] Required := by
  refine advance 0 3 ?_ step384612
  decide +kernel

theorem step220797 : Forces 13 101 12 [1,5,7,0,4,10,0,3,0,8,9,2] [] Required := by
  refine advance 1 3 ?_ step314100
  decide +kernel

theorem step142720 : Forces 13 101 11 [1,5,7,0,4,10,0,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step220797
  decide +kernel

theorem step142721 : Forces 13 101 11 [1,5,7,0,4,0,10,3,0,8,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142722 : Forces 13 101 11 [1,5,7,0,4,0,0,3,10,8,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step81928 : Forces 13 101 10 [1,5,7,0,4,0,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step142718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142719⟩, True.intro⟩, step142720⟩, step142721⟩, True.intro⟩, step142722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39216 : Forces 13 101 9 [1,5,7,0,4,0,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81924⟩, True.intro⟩, step81925⟩, step81926⟩, True.intro⟩, step81927⟩, True.intro⟩, step81928⟩, True.intro⟩
  decide +kernel

theorem step81929 : Forces 13 101 10 [1,5,7,0,4,0,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step81930 : Forces 13 101 10 [1,5,7,9,4,0,0,3,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step81931 : Forces 13 101 10 [1,5,7,0,4,9,0,3,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step81932 : Forces 13 101 10 [1,5,7,0,4,0,9,3,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step81933 : Forces 13 101 10 [1,5,7,0,4,0,0,3,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step81934 : Forces 13 101 10 [1,5,7,0,4,0,0,3,0,9,8,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step39217 : Forces 13 101 9 [1,5,7,0,4,0,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81930⟩, True.intro⟩, step81931⟩, step81932⟩, True.intro⟩, step81933⟩, step81934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17622 : Forces 13 101 8 [1,5,7,0,4,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39212⟩, True.intro⟩, step39213⟩, step39214⟩, True.intro⟩, step39215⟩, step39216⟩, step39217⟩, True.intro⟩
  decide +kernel

theorem step17623 : Forces 13 101 8 [1,5,0,7,4,0,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(215,p 0xcb2c9894154c8314418834618830c2),(108,p 0xcb2c9894154c8314418834518828c2),(537,p 0xcb2c989415448314398834518828c2),(108,p 0xcb2c98941544831439882c518828c2),(322,p 0x19294a22318c)] ?_
  decide +kernel

theorem step39218 : Forces 13 101 9 [1,5,0,0,4,7,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step81935 : Forces 13 101 10 [1,5,8,0,4,7,0,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step81936 : Forces 13 101 10 [1,5,8,9,4,7,0,3,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step81937 : Forces 13 101 10 [1,5,8,0,4,7,9,3,0,0,0,2] [] Required := by
  refine priced 16 [(2,p 0xcb2a94940949c58a41842082102),(1,p 0x6594c94a02908),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step81938 : Forces 13 101 10 [1,5,8,0,4,7,0,3,9,0,0,2] [] Required := by
  refine priced 10000 [(395,p 0x32c98a48c520a92730939468c41862083102),(131,p 0x32c98a48c520990730839468c41862083102),(395,p 0x32c98a48c520990730839468a41852082902),(132,p 0xc94a50839c2108),(1052,p 0x64a52841ce),(132,p 0x325294)] ?_
  decide +kernel

theorem step142723 : Forces 13 101 11 [1,5,8,0,4,7,0,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142724 : Forces 13 101 11 [1,5,8,10,4,7,0,3,0,9,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step142725 : Forces 13 101 11 [1,5,8,0,4,7,10,3,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142726 : Forces 13 101 11 [1,5,8,0,4,7,0,3,10,9,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step440295 : Forces 13 101 16 [1,5,8,0,4,7,0,3,0,9,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440296 : Forces 13 101 16 [1,5,8,15,4,7,0,3,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step447706 : Forces 13 101 17 [1,5,8,0,4,7,15,3,0,9,10,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447707 : Forces 13 101 17 [1,5,8,16,4,7,15,3,0,9,10,2] [] Required := by
  refine collision 1 4 4 8 29 ?_
  decide +kernel

theorem step447708 : Forces 13 101 17 [1,5,8,0,4,7,15,3,16,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step440297 : Forces 13 101 16 [1,5,8,0,4,7,15,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step447706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447709 : Forces 13 101 17 [1,5,8,0,4,7,0,3,15,9,10,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447710 : Forces 13 101 17 [1,5,8,16,4,7,0,3,15,9,10,2] [] Required := by
  refine collision 0 5 8 11 34 ?_
  decide +kernel

theorem step447711 : Forces 13 101 17 [1,5,8,0,4,7,16,3,15,9,10,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step440298 : Forces 13 101 16 [1,5,8,0,4,7,0,3,15,9,10,2] [] Required := by
  refine splitGap ?_ step447709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447710⟩, True.intro⟩, True.intro⟩, step447711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422374 : Forces 13 101 15 [1,5,8,0,4,7,0,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step440295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440296⟩, True.intro⟩, True.intro⟩, step440297⟩, True.intro⟩, step440298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384613 : Forces 13 101 14 [1,5,8,0,4,7,0,3,0,9,10,2] [] Required := by
  refine advance 0 3 ?_ step422374
  decide +kernel

theorem step314101 : Forces 13 101 13 [1,5,8,0,4,7,0,3,0,9,10,2] [] Required := by
  refine advance 1 3 ?_ step384613
  decide +kernel

theorem step220798 : Forces 13 101 12 [1,5,8,0,4,7,0,3,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step314101
  decide +kernel

theorem step142727 : Forces 13 101 11 [1,5,8,0,4,7,0,3,0,9,10,2] [] Required := by
  refine advance 4 6 ?_ step220798
  decide +kernel

theorem step81939 : Forces 13 101 10 [1,5,8,0,4,7,0,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step142723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142724⟩, True.intro⟩, True.intro⟩, step142725⟩, True.intro⟩, step142726⟩, True.intro⟩, step142727⟩, True.intro⟩
  decide +kernel

theorem step81940 : Forces 13 101 10 [1,5,8,0,4,7,0,3,0,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step39219 : Forces 13 101 9 [1,5,8,0,4,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81936⟩, True.intro⟩, True.intro⟩, step81937⟩, True.intro⟩, step81938⟩, step81939⟩, step81940⟩, True.intro⟩
  decide +kernel

theorem step39220 : Forces 13 101 9 [1,5,0,8,4,7,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step39221 : Forces 13 101 9 [1,5,0,0,4,7,8,3,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step39222 : Forces 13 101 9 [1,5,0,0,4,7,0,3,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step81941 : Forces 13 101 10 [1,5,0,0,4,7,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142728 : Forces 13 101 11 [1,5,9,0,4,7,0,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142729 : Forces 13 101 11 [1,5,9,10,4,7,0,3,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step142730 : Forces 13 101 11 [1,5,9,0,4,7,10,3,0,8,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step142731 : Forces 13 101 11 [1,5,9,0,4,7,0,3,10,8,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step384614 : Forces 13 101 14 [1,5,9,0,4,7,0,3,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384615 : Forces 13 101 14 [1,5,9,13,4,7,0,3,0,8,10,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step384616 : Forces 13 101 14 [1,5,9,0,4,7,13,3,0,8,10,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step450084 : Forces 13 101 18 [1,5,9,0,4,7,0,3,13,8,10,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450085 : Forces 13 101 18 [1,5,9,17,4,7,0,3,13,8,10,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step450086 : Forces 13 101 18 [1,5,9,0,4,7,17,3,13,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step447712 : Forces 13 101 17 [1,5,9,0,4,7,0,3,13,8,10,2] [] Required := by
  refine splitGap ?_ step450084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450085⟩, True.intro⟩, True.intro⟩, step450086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440299 : Forces 13 101 16 [1,5,9,0,4,7,0,3,13,8,10,2] [] Required := by
  refine advance 7 9 ?_ step447712
  decide +kernel

theorem step422375 : Forces 13 101 15 [1,5,9,0,4,7,0,3,13,8,10,2] [] Required := by
  refine advance 0 3 ?_ step440299
  decide +kernel

theorem step384617 : Forces 13 101 14 [1,5,9,0,4,7,0,3,13,8,10,2] [] Required := by
  refine advance 1 3 ?_ step422375
  decide +kernel

theorem step314102 : Forces 13 101 13 [1,5,9,0,4,7,0,3,0,8,10,2] [] Required := by
  refine splitGap ?_ step384614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384615⟩, True.intro⟩, True.intro⟩, step384616⟩, True.intro⟩, step384617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220799 : Forces 13 101 12 [1,5,9,0,4,7,0,3,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step314102
  decide +kernel

theorem step142732 : Forces 13 101 11 [1,5,9,0,4,7,0,3,0,8,10,2] [] Required := by
  refine advance 4 6 ?_ step220799
  decide +kernel

theorem step81942 : Forces 13 101 10 [1,5,9,0,4,7,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step142728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142729⟩, True.intro⟩, True.intro⟩, step142730⟩, True.intro⟩, step142731⟩, True.intro⟩, step142732⟩, True.intro⟩
  decide +kernel

theorem step81943 : Forces 13 101 10 [1,5,0,9,4,7,0,3,0,8,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81944 : Forces 13 101 10 [1,5,0,0,4,7,9,3,0,8,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step81945 : Forces 13 101 10 [1,5,0,0,4,7,0,3,9,8,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step81946 : Forces 13 101 10 [1,5,0,0,4,7,0,3,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step39223 : Forces 13 101 9 [1,5,0,0,4,7,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81942⟩, step81943⟩, True.intro⟩, True.intro⟩, step81944⟩, True.intro⟩, step81945⟩, True.intro⟩, step81946⟩, True.intro⟩
  decide +kernel

theorem step81947 : Forces 13 101 10 [1,5,0,0,4,7,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314103 : Forces 13 101 13 [1,5,9,0,4,7,0,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step314104 : Forces 13 101 13 [1,5,9,12,4,7,0,3,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step314105 : Forces 13 101 13 [1,5,9,0,4,7,12,3,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step314106 : Forces 13 101 13 [1,5,9,0,4,7,0,3,12,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step384618 : Forces 13 101 14 [1,5,9,0,4,7,0,3,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384619 : Forces 13 101 14 [1,5,9,13,4,7,0,3,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step384620 : Forces 13 101 14 [1,5,9,0,4,7,13,3,0,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step450087 : Forces 13 101 18 [1,5,9,0,4,7,0,3,13,12,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450088 : Forces 13 101 18 [1,5,9,17,4,7,0,3,13,12,8,2] [] Required := by
  refine collision 1 5 8 12 35 ?_
  decide +kernel

theorem step450089 : Forces 13 101 18 [1,5,9,0,4,7,17,3,13,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step447713 : Forces 13 101 17 [1,5,9,0,4,7,0,3,13,12,8,2] [] Required := by
  refine splitGap ?_ step450087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450088⟩, True.intro⟩, True.intro⟩, step450089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440300 : Forces 13 101 16 [1,5,9,0,4,7,0,3,13,12,8,2] [] Required := by
  refine advance 7 9 ?_ step447713
  decide +kernel

theorem step422376 : Forces 13 101 15 [1,5,9,0,4,7,0,3,13,12,8,2] [] Required := by
  refine advance 0 3 ?_ step440300
  decide +kernel

theorem step384621 : Forces 13 101 14 [1,5,9,0,4,7,0,3,13,12,8,2] [] Required := by
  refine advance 1 3 ?_ step422376
  decide +kernel

theorem step314107 : Forces 13 101 13 [1,5,9,0,4,7,0,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step384618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384619⟩, True.intro⟩, True.intro⟩, step384620⟩, True.intro⟩, step384621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220800 : Forces 13 101 12 [1,5,9,0,4,7,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step314103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314104⟩, True.intro⟩, True.intro⟩, step314105⟩, True.intro⟩, step314106⟩, step314107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142733 : Forces 13 101 11 [1,5,9,0,4,7,0,3,0,0,8,2] [] Required := by
  refine advance 4 6 ?_ step220800
  decide +kernel

theorem step81948 : Forces 13 101 10 [1,5,9,0,4,7,0,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142733
  decide +kernel

theorem step81949 : Forces 13 101 10 [1,5,0,9,4,7,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step81950 : Forces 13 101 10 [1,5,0,0,4,7,9,3,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x653252812938d1c318818c2)] ?_
  decide +kernel

theorem step81951 : Forces 13 101 10 [1,5,0,0,4,7,0,3,9,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a41524e612728f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step314108 : Forces 13 101 13 [1,5,0,0,4,7,0,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step314109 : Forces 13 101 13 [1,5,12,0,4,7,0,3,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314110 : Forces 13 101 13 [1,5,0,12,4,7,0,3,0,9,8,2] [] Required := by
  refine priced 34 [(1,p 0x64c4a0a92730939441c834618830c2),(1,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step314111 : Forces 13 101 13 [1,5,0,0,4,7,12,3,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step384622 : Forces 13 101 14 [1,5,0,0,4,7,0,3,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step384623 : Forces 13 101 14 [1,5,13,0,4,7,0,3,12,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384624 : Forces 13 101 14 [1,5,0,13,4,7,0,3,12,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step384625 : Forces 13 101 14 [1,5,0,0,4,7,13,3,12,9,8,2] [] Required := by
  refine collision 4 7 7 10 24 ?_
  decide +kernel

theorem step314112 : Forces 13 101 13 [1,5,0,0,4,7,0,3,12,9,8,2] [] Required := by
  refine splitGap ?_ step384622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384623⟩, step384624⟩, True.intro⟩, True.intro⟩, step384625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220801 : Forces 13 101 12 [1,5,0,0,4,7,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step314108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314109⟩, step314110⟩, True.intro⟩, True.intro⟩, step314111⟩, True.intro⟩, step314112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142734 : Forces 13 101 11 [1,5,0,0,4,7,0,3,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step220801
  decide +kernel

theorem step81952 : Forces 13 101 10 [1,5,0,0,4,7,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step142734
  decide +kernel

theorem step39224 : Forces 13 101 9 [1,5,0,0,4,7,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81948⟩, step81949⟩, True.intro⟩, True.intro⟩, step81950⟩, True.intro⟩, step81951⟩, step81952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17624 : Forces 13 101 8 [1,5,0,0,4,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39219⟩, step39220⟩, True.intro⟩, True.intro⟩, step39221⟩, True.intro⟩, step39222⟩, step39223⟩, step39224⟩, True.intro⟩
  decide +kernel

theorem step39225 : Forces 13 101 9 [1,5,0,0,4,0,7,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step81953 : Forces 13 101 10 [1,5,8,0,4,0,7,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step81954 : Forces 13 101 10 [1,5,8,9,4,0,7,3,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step81955 : Forces 13 101 10 [1,5,8,0,4,9,7,3,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step81956 : Forces 13 101 10 [1,5,8,0,4,0,7,3,9,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x32c98a48c520628e4c931488c41852082902),(1667,p 0x5ad6)] ?_
  decide +kernel

theorem step220802 : Forces 13 101 12 [1,5,8,0,4,0,7,3,0,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step220803 : Forces 13 101 12 [1,5,8,11,4,0,7,3,0,9,0,2] [] Required := by
  refine priced 10001 [(476,p 0x3262d464c4a0524e4c83143188),(953,p 0x19316a2a5250252722398a),(1190,p 0xc5ac318c)] ?_
  decide +kernel

theorem step220804 : Forces 13 101 12 [1,5,8,0,4,11,7,3,0,9,0,2] [] Required := by
  refine priced 10002 [(476,p 0xc98b519312814938949868a41852082902),(953,p 0x64c5a8a94940949c58a41842082102),(1190,p 0x62d6)] ?_
  decide +kernel

theorem step220805 : Forces 13 101 12 [1,5,8,0,4,0,7,3,11,9,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step220806 : Forces 13 101 12 [1,5,8,0,4,0,7,3,0,9,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step142735 : Forces 13 101 11 [1,5,8,0,4,0,7,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step220802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220803⟩, True.intro⟩, step220804⟩, True.intro⟩, True.intro⟩, step220805⟩, True.intro⟩, step220806⟩, True.intro⟩
  decide +kernel

theorem step81957 : Forces 13 101 10 [1,5,8,0,4,0,7,3,0,9,0,2] [] Required := by
  refine advance 6 8 ?_ step142735
  decide +kernel

theorem step314113 : Forces 13 101 13 [1,5,8,0,4,0,7,3,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step314114 : Forces 13 101 13 [1,5,8,12,4,0,7,3,0,0,9,2] [] Required := by
  refine priced 5 [(1,p 0x1954a4a04a4e4463143188)] ?_
  decide +kernel

theorem step314115 : Forces 13 101 13 [1,5,8,0,4,12,7,3,0,0,9,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step314116 : Forces 13 101 13 [1,5,8,0,4,0,7,3,12,0,9,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step440301 : Forces 13 101 16 [1,5,8,0,4,0,7,3,0,12,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step440302 : Forces 13 101 16 [1,5,8,15,4,0,7,3,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step447714 : Forces 13 101 17 [1,5,8,0,4,15,7,3,0,12,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447715 : Forces 13 101 17 [1,5,8,16,4,15,7,3,0,12,9,2] [] Required := by
  refine collision 1 4 4 8 29 ?_
  decide +kernel

theorem step447716 : Forces 13 101 17 [1,5,8,0,4,15,7,3,16,12,9,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step440303 : Forces 13 101 16 [1,5,8,0,4,15,7,3,0,12,9,2] [] Required := by
  refine splitGap ?_ step447714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447717 : Forces 13 101 17 [1,5,8,0,4,0,7,3,15,12,9,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step447718 : Forces 13 101 17 [1,5,8,16,4,0,7,3,15,12,9,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step447719 : Forces 13 101 17 [1,5,8,0,4,16,7,3,15,12,9,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step440304 : Forces 13 101 16 [1,5,8,0,4,0,7,3,15,12,9,2] [] Required := by
  refine splitGap ?_ step447717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447718⟩, True.intro⟩, step447719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422377 : Forces 13 101 15 [1,5,8,0,4,0,7,3,0,12,9,2] [] Required := by
  refine splitGap ?_ step440301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440302⟩, True.intro⟩, step440303⟩, True.intro⟩, True.intro⟩, step440304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384626 : Forces 13 101 14 [1,5,8,0,4,0,7,3,0,12,9,2] [] Required := by
  refine advance 0 3 ?_ step422377
  decide +kernel

theorem step314117 : Forces 13 101 13 [1,5,8,0,4,0,7,3,0,12,9,2] [] Required := by
  refine advance 1 3 ?_ step384626
  decide +kernel

theorem step220807 : Forces 13 101 12 [1,5,8,0,4,0,7,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step314113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314114⟩, True.intro⟩, step314115⟩, True.intro⟩, True.intro⟩, step314116⟩, step314117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142736 : Forces 13 101 11 [1,5,8,0,4,0,7,3,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step220807
  decide +kernel

theorem step81958 : Forces 13 101 10 [1,5,8,0,4,0,7,3,0,0,9,2] [] Required := by
  refine advance 6 8 ?_ step142736
  decide +kernel

theorem step39226 : Forces 13 101 9 [1,5,8,0,4,0,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81954⟩, True.intro⟩, step81955⟩, True.intro⟩, True.intro⟩, step81956⟩, step81957⟩, step81958⟩, True.intro⟩
  decide +kernel

theorem step39227 : Forces 13 101 9 [1,5,0,8,4,0,7,3,0,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0x65964c4a0524e4c831441882c518828c2),(370,p 0x65954a4a04a4e44831431882c518828c2),(741,p 0x325294)] ?_
  decide +kernel

theorem step39228 : Forces 13 101 9 [1,5,0,0,4,8,7,3,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x65964c4a0624e312616929344818840c2),(204,p 0x65964c4a0624e29261492933c618830c2),(1225,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step39229 : Forces 13 101 9 [1,5,0,0,4,0,7,3,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a40c51c992628f2c518828c2),(1,p 0x659314914a40a51c992628f2c518828c2),(2,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step81959 : Forces 13 101 10 [1,5,0,0,4,0,7,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220808 : Forces 13 101 12 [1,5,9,0,4,0,7,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step220809 : Forces 13 101 12 [1,5,9,11,4,0,7,3,0,8,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step220810 : Forces 13 101 12 [1,5,9,0,4,11,7,3,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step220811 : Forces 13 101 12 [1,5,9,0,4,0,7,3,11,8,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step314118 : Forces 13 101 13 [1,5,9,0,4,0,7,3,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step314119 : Forces 13 101 13 [1,5,9,12,4,0,7,3,0,8,11,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step314120 : Forces 13 101 13 [1,5,9,0,4,12,7,3,0,8,11,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step314121 : Forces 13 101 13 [1,5,9,0,4,0,7,3,12,8,11,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step220812 : Forces 13 101 12 [1,5,9,0,4,0,7,3,0,8,11,2] [] Required := by
  refine splitGap ?_ step314118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314119⟩, True.intro⟩, step314120⟩, True.intro⟩, True.intro⟩, step314121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142737 : Forces 13 101 11 [1,5,9,0,4,0,7,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step220808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220809⟩, True.intro⟩, step220810⟩, True.intro⟩, True.intro⟩, step220811⟩, True.intro⟩, step220812⟩, True.intro⟩
  decide +kernel

theorem step81960 : Forces 13 101 10 [1,5,9,0,4,0,7,3,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step142737
  decide +kernel

theorem step81961 : Forces 13 101 10 [1,5,0,9,4,0,7,3,0,8,0,2] [] Required := by
  refine priced 10001 [(741,p 0x3262d464c4a0524e4c831441882c518828c2),(370,p 0x3262d454a4a04a4e44831431882c518828c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step81962 : Forces 13 101 10 [1,5,0,0,4,9,7,3,0,8,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step81963 : Forces 13 101 10 [1,5,0,0,4,0,7,3,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step314122 : Forces 13 101 13 [1,5,0,0,4,0,7,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314123 : Forces 13 101 13 [1,5,12,0,4,0,7,3,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step384627 : Forces 13 101 14 [1,5,0,12,4,0,7,3,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384628 : Forces 13 101 14 [1,5,13,12,4,0,7,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384629 : Forces 13 101 14 [1,5,0,12,4,13,7,3,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step384630 : Forces 13 101 14 [1,5,0,12,4,0,7,3,13,8,9,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step314124 : Forces 13 101 13 [1,5,0,12,4,0,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step384627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384628⟩, True.intro⟩, True.intro⟩, step384629⟩, True.intro⟩, True.intro⟩, step384630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314125 : Forces 13 101 13 [1,5,0,0,4,12,7,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step314126 : Forces 13 101 13 [1,5,0,0,4,0,7,3,12,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step220813 : Forces 13 101 12 [1,5,0,0,4,0,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step314122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314123⟩, step314124⟩, True.intro⟩, step314125⟩, True.intro⟩, True.intro⟩, step314126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142738 : Forces 13 101 11 [1,5,0,0,4,0,7,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step220813
  decide +kernel

theorem step81964 : Forces 13 101 10 [1,5,0,0,4,0,7,3,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step142738
  decide +kernel

theorem step39230 : Forces 13 101 9 [1,5,0,0,4,0,7,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81960⟩, step81961⟩, True.intro⟩, step81962⟩, True.intro⟩, True.intro⟩, step81963⟩, True.intro⟩, step81964⟩, True.intro⟩
  decide +kernel

theorem step39231 : Forces 13 101 9 [1,5,0,0,4,0,7,3,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17625 : Forces 13 101 8 [1,5,0,0,4,0,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39226⟩, step39227⟩, True.intro⟩, step39228⟩, True.intro⟩, True.intro⟩, step39229⟩, step39230⟩, step39231⟩, True.intro⟩
  decide +kernel

theorem step17626 : Forces 13 101 8 [1,5,0,0,4,0,0,3,7,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2629231482a992628d34618830c2),(667,p 0xcb2629231482a992628d2c518828c2)] ?_
  decide +kernel

end Pure13L101

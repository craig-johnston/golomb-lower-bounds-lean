import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5834 : Forces 13 101 7 [1,0,0,0,5,0,0,2,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step5835 : Forces 13 101 7 [1,6,0,0,5,0,0,2,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step27874 : Forces 13 101 9 [1,0,6,0,5,0,0,2,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step112437 : Forces 13 101 11 [1,8,6,0,5,0,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step112438 : Forces 13 101 11 [1,8,6,10,5,0,0,2,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step112439 : Forces 13 101 11 [1,8,6,0,5,10,0,2,0,0,3,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step180040 : Forces 13 101 12 [1,8,6,0,5,0,10,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step180041 : Forces 13 101 12 [1,8,6,11,5,0,10,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357544 : Forces 13 101 14 [1,8,6,0,5,11,10,2,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step357545 : Forces 13 101 14 [1,8,6,13,5,11,10,2,0,0,3,4] [] Required := by
  refine collision 0 4 4 8 28 ?_
  decide +kernel

theorem step357546 : Forces 13 101 14 [1,8,6,0,5,11,10,2,13,0,3,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step357547 : Forces 13 101 14 [1,8,6,0,5,11,10,2,0,13,3,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step267970 : Forces 13 101 13 [1,8,6,0,5,11,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step357544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357546⟩, step357547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180042 : Forces 13 101 12 [1,8,6,0,5,11,10,2,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step267970
  decide +kernel

theorem step180043 : Forces 13 101 12 [1,8,6,0,5,0,10,2,11,0,3,4] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step180044 : Forces 13 101 12 [1,8,6,0,5,0,10,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step112440 : Forces 13 101 11 [1,8,6,0,5,0,10,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step180040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180041⟩, True.intro⟩, step180042⟩, True.intro⟩, True.intro⟩, step180043⟩, step180044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112441 : Forces 13 101 11 [1,8,6,0,5,0,0,2,10,0,3,4] [] Required := by
  refine priced 9997 [(1034,p 0x19314918a4134c831468a41852082902),(345,p 0x5a944463182108),(345,p 0x4463182108),(345,p 0x1e318c)] ?_
  decide +kernel

theorem step112442 : Forces 13 101 11 [1,8,6,0,5,0,0,2,0,10,3,4] [] Required := by
  refine priced 9 [(1,p 0x2a4a5044f18c5162106),(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142908),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step59859 : Forces 13 101 10 [1,8,6,0,5,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112438⟩, True.intro⟩, step112439⟩, step112440⟩, True.intro⟩, step112441⟩, step112442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27875 : Forces 13 101 9 [1,8,6,0,5,0,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step59859
  decide +kernel

theorem step27876 : Forces 13 101 9 [1,0,6,8,5,0,0,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step59860 : Forces 13 101 10 [1,0,6,0,5,8,0,2,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step180045 : Forces 13 101 12 [1,9,6,0,5,8,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180046 : Forces 13 101 12 [1,9,6,11,5,8,0,2,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step180047 : Forces 13 101 12 [1,9,6,0,5,8,11,2,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step180048 : Forces 13 101 12 [1,9,6,0,5,8,0,2,11,0,3,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step180049 : Forces 13 101 12 [1,9,6,0,5,8,0,2,0,11,3,4] [] Required := by
  refine priced 9999 [(714,p 0x64c4a0990730839468c41852082902),(1429,p 0x264a504473982908),(357,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step112443 : Forces 13 101 11 [1,9,6,0,5,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step180045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180046⟩, True.intro⟩, True.intro⟩, step180047⟩, True.intro⟩, step180048⟩, step180049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59861 : Forces 13 101 10 [1,9,6,0,5,8,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step112443
  decide +kernel

theorem step59862 : Forces 13 101 10 [1,0,6,9,5,8,0,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step59863 : Forces 13 101 10 [1,0,6,0,5,8,9,2,0,0,3,4] [] Required := by
  refine priced 10000 [(313,p 0x1964c4a0624e312612929120831e3882),(138,p 0xcb2625031271693111c83162882),(487,p 0x653252812938910830e1882),(312,p 0xc92948910830e1882),(486,p 0xb92948910830e1882)] ?_
  decide +kernel

theorem step59864 : Forces 13 101 10 [1,0,6,0,5,8,0,2,9,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step59865 : Forces 13 101 10 [1,0,6,0,5,8,0,2,0,9,3,4] [] Required := by
  refine priced 10000 [(347,p 0xc98941320e610728d1883162882),(544,p 0xc98941320e610728d1883122082),(594,p 0x992941120e60e728b10830e1882),(396,p 0x4c94a041ce10840e1882)] ?_
  decide +kernel

theorem step27877 : Forces 13 101 9 [1,0,6,0,5,8,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step59860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59861⟩, True.intro⟩, step59862⟩, True.intro⟩, True.intro⟩, step59863⟩, True.intro⟩, step59864⟩, step59865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59866 : Forces 13 101 10 [1,0,6,0,5,0,8,2,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step59867 : Forces 13 101 10 [1,9,6,0,5,0,8,2,0,0,3,4] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step59868 : Forces 13 101 10 [1,0,6,9,5,0,8,2,0,0,3,4] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(833,p 0x65525281293911cc5122082),(417,p 0x194c94a04a4e1cc60e1882)] ?_
  decide +kernel

theorem step59869 : Forces 13 101 10 [1,0,6,0,5,9,8,2,0,0,3,4] [] Required := by
  refine priced 10000 [(313,p 0x1964c4a0624e312612929120831e3882),(138,p 0xcb2625031271693111c83162882),(487,p 0x653252812938910830e1882),(312,p 0xc92948910830e1882),(486,p 0xb92948910830e1882)] ?_
  decide +kernel

theorem step59870 : Forces 13 101 10 [1,0,6,0,5,0,8,2,9,0,3,4] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step59871 : Forces 13 101 10 [1,0,6,0,5,0,8,2,0,9,3,4] [] Required := by
  refine priced 10003 [(667,p 0xc98940c49c99062911883162882),(666,p 0x4c94a088c628b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step27878 : Forces 13 101 9 [1,0,6,0,5,0,8,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step59866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59867⟩, True.intro⟩, step59868⟩, True.intro⟩, step59869⟩, True.intro⟩, True.intro⟩, step59870⟩, step59871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27879 : Forces 13 101 9 [1,0,6,0,5,0,0,2,8,0,3,4] [] Required := by
  refine priced 40 [(1,p 0x326292314832a92628f1883162882),(2,p 0x326292314826990628f1483162882),(1,p 0x326292314826990628d1483162882)] ?_
  decide +kernel

theorem step27880 : Forces 13 101 9 [1,0,6,0,5,0,0,2,0,8,3,4] [] Required := by
  refine priced 9999 [(500,p 0x1931282a890628d1883162882),(333,p 0x19312826890628d1483122082),(834,p 0x1325282288c628b10830e1882),(166,p 0x4c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step12740 : Forces 13 101 8 [1,0,6,0,5,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step27874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27875⟩, True.intro⟩, step27876⟩, True.intro⟩, step27877⟩, step27878⟩, True.intro⟩, step27879⟩, step27880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5836 : Forces 13 101 7 [1,0,6,0,5,0,0,2,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12740
  decide +kernel

theorem step5837 : Forces 13 101 7 [1,0,0,6,5,0,0,2,0,0,3,4] [] Required := by
  refine priced 10003 [(526,p 0x65931282699062883106962882),(527,p 0x65931282689062873105962882)] ?_
  decide +kernel

theorem step27881 : Forces 13 101 9 [1,0,0,0,5,6,0,2,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step112444 : Forces 13 101 11 [1,8,0,0,5,6,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step267971 : Forces 13 101 13 [1,8,10,0,5,6,0,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step267972 : Forces 13 101 13 [1,8,10,12,5,6,0,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step267973 : Forces 13 101 13 [1,8,10,0,5,6,12,2,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step267974 : Forces 13 101 13 [1,8,10,0,5,6,0,2,12,0,3,4] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939478c41862083102),(271,p 0xc98a48c520992730939468c41852082902),(270,p 0xc98a48c520992730939468a41842082102),(270,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step267975 : Forces 13 101 13 [1,8,10,0,5,6,0,2,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step180050 : Forces 13 101 12 [1,8,10,0,5,6,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267972⟩, True.intro⟩, True.intro⟩, step267973⟩, True.intro⟩, step267974⟩, step267975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112445 : Forces 13 101 11 [1,8,10,0,5,6,0,2,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step180050
  decide +kernel

theorem step112446 : Forces 13 101 11 [1,8,0,10,5,6,0,2,0,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112447 : Forces 13 101 11 [1,8,0,0,5,6,10,2,0,0,3,4] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step112448 : Forces 13 101 11 [1,8,0,0,5,6,0,2,10,0,3,4] [] Required := by
  refine priced 9997 [(345,p 0x19314918a41724e612728f2c518828c2),(345,p 0x19314918a41324e610728f2c518828c2),(344,p 0x19314918a41324e610728d2c518828c2)] ?_
  decide +kernel

theorem step267976 : Forces 13 101 13 [1,8,0,0,5,6,0,2,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step408150 : Forces 13 101 15 [1,8,12,0,5,6,0,2,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step408151 : Forces 13 101 15 [1,8,12,14,5,6,0,2,0,10,3,4] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c8)] ?_
  decide +kernel

theorem step408152 : Forces 13 101 15 [1,8,12,0,5,6,14,2,0,10,3,4] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step408153 : Forces 13 101 15 [1,8,12,0,5,6,0,2,14,10,3,4] [] Required := by
  refine priced 10000 [(667,p 0x992730839468c41852082902),(666,p 0x2641cc20e51a2906)] ?_
  decide +kernel

theorem step357548 : Forces 13 101 14 [1,8,12,0,5,6,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step408150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408151⟩, True.intro⟩, True.intro⟩, step408152⟩, True.intro⟩, step408153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267977 : Forces 13 101 13 [1,8,12,0,5,6,0,2,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step357548
  decide +kernel

theorem step267978 : Forces 13 101 13 [1,8,0,12,5,6,0,2,0,10,3,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step267979 : Forces 13 101 13 [1,8,0,0,5,6,12,2,0,10,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x19312812938d2c318818c2),(4445,p 0x1218c6)] ?_
  decide +kernel

theorem step267980 : Forces 13 101 13 [1,8,0,0,5,6,0,2,12,10,3,4] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step180051 : Forces 13 101 12 [1,8,0,0,5,6,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step267976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267977⟩, step267978⟩, True.intro⟩, True.intro⟩, step267979⟩, True.intro⟩, step267980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112449 : Forces 13 101 11 [1,8,0,0,5,6,0,2,0,10,3,4] [] Required := by
  refine advance 4 6 ?_ step180051
  decide +kernel

theorem step59872 : Forces 13 101 10 [1,8,0,0,5,6,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112445⟩, step112446⟩, True.intro⟩, True.intro⟩, step112447⟩, True.intro⟩, step112448⟩, step112449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27882 : Forces 13 101 9 [1,8,0,0,5,6,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step59872
  decide +kernel

theorem step59873 : Forces 13 101 10 [1,0,8,0,5,6,0,2,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step267981 : Forces 13 101 13 [1,9,8,0,5,6,0,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step267982 : Forces 13 101 13 [1,9,8,12,5,6,0,2,0,0,3,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step267983 : Forces 13 101 13 [1,9,8,0,5,6,12,2,0,0,3,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step267984 : Forces 13 101 13 [1,9,8,0,5,6,0,2,12,0,3,4] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939478c41862083102),(271,p 0xc98a48c520992730939468c41852082902),(270,p 0xc98a48c520992730939468a41842082102),(270,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step357549 : Forces 13 101 14 [1,9,8,0,5,6,0,2,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step357550 : Forces 13 101 14 [1,9,8,13,5,6,0,2,0,12,3,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step357551 : Forces 13 101 14 [1,9,8,0,5,6,13,2,0,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step357552 : Forces 13 101 14 [1,9,8,0,5,6,0,2,13,12,3,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step267985 : Forces 13 101 13 [1,9,8,0,5,6,0,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step357549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357550⟩, True.intro⟩, True.intro⟩, step357551⟩, True.intro⟩, step357552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180052 : Forces 13 101 12 [1,9,8,0,5,6,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267982⟩, True.intro⟩, True.intro⟩, step267983⟩, True.intro⟩, step267984⟩, step267985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112450 : Forces 13 101 11 [1,9,8,0,5,6,0,2,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step180052
  decide +kernel

theorem step59874 : Forces 13 101 10 [1,9,8,0,5,6,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step112450
  decide +kernel

theorem step59875 : Forces 13 101 10 [1,0,8,9,5,6,0,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step59876 : Forces 13 101 10 [1,0,8,0,5,6,9,2,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step59877 : Forces 13 101 10 [1,0,8,0,5,6,0,2,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step59878 : Forces 13 101 10 [1,0,8,0,5,6,0,2,0,9,3,4] [] Required := by
  refine priced 9998 [(1034,p 0xc98941320e610728d1883122082),(345,p 0x992941120e610728d14830e1882),(690,p 0x1ce70a1082),(517,p 0xa1082)] ?_
  decide +kernel

theorem step27883 : Forces 13 101 9 [1,0,8,0,5,6,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step59873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59874⟩, True.intro⟩, step59875⟩, True.intro⟩, True.intro⟩, step59876⟩, True.intro⟩, step59877⟩, step59878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27884 : Forces 13 101 9 [1,0,0,8,5,6,0,2,0,0,3,4] [] Required := by
  refine priced 10000 [(118,p 0x32c98941524e610728839069a3082),(706,p 0x32c98941524e61072883906962882),(117,p 0x32c98941120e61072883906962882),(353,p 0xb52838a1082)] ?_
  decide +kernel

theorem step27885 : Forces 13 101 9 [1,0,0,0,5,6,8,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step27886 : Forces 13 101 9 [1,0,0,0,5,6,0,2,8,0,3,4] [] Required := by
  refine priced 10001 [(154,p 0x32629231482e49cc24e51e5962882),(769,p 0x32629231482649cc20e51e5962882),(154,p 0x32629231482649cc20e51a58e1882)] ?_
  decide +kernel

theorem step27887 : Forces 13 101 9 [1,0,0,0,5,6,0,2,0,8,3,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step12741 : Forces 13 101 8 [1,0,0,0,5,6,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step27881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27882⟩, step27883⟩, step27884⟩, True.intro⟩, True.intro⟩, step27885⟩, True.intro⟩, step27886⟩, step27887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5838 : Forces 13 101 7 [1,0,0,0,5,6,0,2,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12741
  decide +kernel

theorem step5839 : Forces 13 101 7 [1,0,0,0,5,0,6,2,0,0,3,4] [] Required := by
  refine priced 10003 [(625,p 0x659312818939324c5227962882),(313,p 0x655252812939120c51648e1882),(937,p 0x294a1238a1082),(938,p 0x38a1082)] ?_
  decide +kernel

theorem step5840 : Forces 13 101 7 [1,0,0,0,5,0,0,2,6,0,3,4] [] Required := by
  refine priced 40 [(1,p 0x64c524629065524c51e6962882),(2,p 0x64c52462904d324c51a6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step5841 : Forces 13 101 7 [1,0,0,0,5,0,0,2,0,6,3,4] [] Required := by
  refine priced 10003 [(526,p 0x32625055120c51a6962882),(527,p 0x3262504d120c51a5922082),(1052,p 0x44d18c51238a1082)] ?_
  decide +kernel

theorem step2231 : Forces 13 101 6 [1,0,0,0,5,0,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step5834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5835⟩, step5836⟩, step5837⟩, True.intro⟩, step5838⟩, step5839⟩, True.intro⟩, step5840⟩, step5841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5842 : Forces 13 101 7 [1,0,0,0,0,5,0,2,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step5843 : Forces 13 101 7 [1,6,0,0,0,5,0,2,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5844 : Forces 13 101 7 [1,0,6,0,0,5,0,2,0,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x65931282649cc44d1883162882),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step27888 : Forces 13 101 9 [1,0,0,6,0,5,0,2,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step112451 : Forces 13 101 11 [1,8,0,6,0,5,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180053 : Forces 13 101 12 [1,8,10,6,0,5,0,2,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step180054 : Forces 13 101 12 [1,8,10,6,11,5,0,2,0,0,3,4] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step180055 : Forces 13 101 12 [1,8,10,6,0,5,11,2,0,0,3,4] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step180056 : Forces 13 101 12 [1,8,10,6,0,5,0,2,11,0,3,4] [] Required := by
  refine priced 9999 [(339,p 0xc98a48c520a92731120a40c51852882942),(678,p 0x32629231482649cc4462903146),(169,p 0x18a51320e61a2948)] ?_
  decide +kernel

theorem step180057 : Forces 13 101 12 [1,8,10,6,0,5,0,2,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step112452 : Forces 13 101 11 [1,8,10,6,0,5,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step180053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180054⟩, True.intro⟩, step180055⟩, True.intro⟩, step180056⟩, step180057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112453 : Forces 13 101 11 [1,8,0,6,10,5,0,2,0,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112454 : Forces 13 101 11 [1,8,0,6,0,5,10,2,0,0,3,4] [] Required := by
  refine priced 10000 [(714,p 0x1964c4a0524e252622414834418820c2),(238,p 0xca64a5025271a294824418820c2),(715,p 0x65325281a294824318818c2)] ?_
  decide +kernel

theorem step112455 : Forces 13 101 11 [1,8,0,6,0,5,0,2,10,0,3,4] [] Required := by
  refine priced 17 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0x19314916a41324e62231482c418820c2)] ?_
  decide +kernel

theorem step180058 : Forces 13 101 12 [1,8,0,6,0,5,0,2,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180059 : Forces 13 101 12 [1,8,11,6,0,5,0,2,0,10,3,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step180060 : Forces 13 101 12 [1,8,0,6,11,5,0,2,0,10,3,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step180061 : Forces 13 101 12 [1,8,0,6,0,5,11,2,0,10,3,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step180062 : Forces 13 101 12 [1,8,0,6,0,5,0,2,11,10,3,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step112456 : Forces 13 101 11 [1,8,0,6,0,5,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step180058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180059⟩, True.intro⟩, step180060⟩, True.intro⟩, step180061⟩, True.intro⟩, step180062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59879 : Forces 13 101 10 [1,8,0,6,0,5,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112452⟩, True.intro⟩, step112453⟩, True.intro⟩, step112454⟩, True.intro⟩, step112455⟩, step112456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27889 : Forces 13 101 9 [1,8,0,6,0,5,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step59879
  decide +kernel

theorem step27890 : Forces 13 101 9 [1,0,8,6,0,5,0,2,0,0,3,4] [] Required := by
  refine priced 10002 [(345,p 0x32c98941324e622394818a3162882),(517,p 0x32c98941324e622314818a3122082),(690,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step27891 : Forces 13 101 9 [1,0,0,6,8,5,0,2,0,0,3,4] [] Required := by
  refine priced 10000 [(118,p 0x32c98941524e610728839069a3082),(706,p 0x32c98941524e61072883906962882),(117,p 0x32c98941120e61072883906962882),(353,p 0xb52838a1082)] ?_
  decide +kernel

theorem step27892 : Forces 13 101 9 [1,0,0,6,0,5,8,2,0,0,3,4] [] Required := by
  refine priced 9999 [(476,p 0x32c98940c49c624c4c829089a3082),(476,p 0xca64a5034529048e1882),(477,p 0x32992940529438e1882)] ?_
  decide +kernel

theorem step27893 : Forces 13 101 9 [1,0,0,6,0,5,0,2,8,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082)] ?_
  decide +kernel

theorem step59880 : Forces 13 101 10 [1,0,0,6,0,5,0,2,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step267986 : Forces 13 101 13 [1,9,0,6,0,5,0,2,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357553 : Forces 13 101 14 [1,9,12,6,0,5,0,2,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step357554 : Forces 13 101 14 [1,9,12,6,13,5,0,2,0,8,3,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step357555 : Forces 13 101 14 [1,9,12,6,0,5,13,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step357556 : Forces 13 101 14 [1,9,12,6,0,5,0,2,13,8,3,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step267987 : Forces 13 101 13 [1,9,12,6,0,5,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step357553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357554⟩, True.intro⟩, step357555⟩, True.intro⟩, step357556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267988 : Forces 13 101 13 [1,9,0,6,12,5,0,2,0,8,3,4] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c834518828c2),(625,p 0x64c4a0990730839441c834518828c2),(209,p 0x64c4a0990730839441c834418820c2)] ?_
  decide +kernel

theorem step267989 : Forces 13 101 13 [1,9,0,6,0,5,12,2,0,8,3,4] [] Required := by
  refine priced 9998 [(545,p 0x64c4a0524e252622414834418820c2),(182,p 0x64c4a04a4e25262231482c418820c2),(1091,p 0x1325281a294824318818c2)] ?_
  decide +kernel

theorem step267990 : Forces 13 101 13 [1,9,0,6,0,5,0,2,12,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180063 : Forces 13 101 12 [1,9,0,6,0,5,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step267986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267987⟩, True.intro⟩, step267988⟩, True.intro⟩, step267989⟩, True.intro⟩, step267990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112457 : Forces 13 101 11 [1,9,0,6,0,5,0,2,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step180063
  decide +kernel

theorem step59881 : Forces 13 101 10 [1,9,0,6,0,5,0,2,0,8,3,4] [] Required := by
  refine advance 0 2 ?_ step112457
  decide +kernel

theorem step59882 : Forces 13 101 10 [1,0,9,6,0,5,0,2,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step59883 : Forces 13 101 10 [1,0,0,6,9,5,0,2,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step59884 : Forces 13 101 10 [1,0,0,6,0,5,9,2,0,8,3,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step59885 : Forces 13 101 10 [1,0,0,6,0,5,0,2,9,8,3,4] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step27894 : Forces 13 101 9 [1,0,0,6,0,5,0,2,0,8,3,4] [] Required := by
  refine splitGap ?_ step59880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59881⟩, step59882⟩, True.intro⟩, step59883⟩, True.intro⟩, step59884⟩, True.intro⟩, step59885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12742 : Forces 13 101 8 [1,0,0,6,0,5,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step27888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27889⟩, step27890⟩, True.intro⟩, step27891⟩, True.intro⟩, step27892⟩, True.intro⟩, step27893⟩, step27894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5845 : Forces 13 101 7 [1,0,0,6,0,5,0,2,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12742
  decide +kernel

theorem step27895 : Forces 13 101 9 [1,0,0,0,6,5,0,2,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step112458 : Forces 13 101 11 [1,8,0,0,6,5,0,2,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step267991 : Forces 13 101 13 [1,8,10,0,6,5,0,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step267992 : Forces 13 101 13 [1,8,10,12,6,5,0,2,0,0,3,4] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step267993 : Forces 13 101 13 [1,8,10,0,6,5,12,2,0,0,3,4] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step267994 : Forces 13 101 13 [1,8,10,0,6,5,0,2,12,0,3,4] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939478c41862083102),(271,p 0xc98a48c520992730939468c41852082902),(270,p 0xc98a48c520992730939468a41842082102),(270,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step267995 : Forces 13 101 13 [1,8,10,0,6,5,0,2,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step180064 : Forces 13 101 12 [1,8,10,0,6,5,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step267991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267992⟩, True.intro⟩, True.intro⟩, step267993⟩, True.intro⟩, step267994⟩, step267995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112459 : Forces 13 101 11 [1,8,10,0,6,5,0,2,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step180064
  decide +kernel

theorem step112460 : Forces 13 101 11 [1,8,0,10,6,5,0,2,0,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112461 : Forces 13 101 11 [1,8,0,0,6,5,10,2,0,0,3,4] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step112462 : Forces 13 101 11 [1,8,0,0,6,5,0,2,10,0,3,4] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41728e612729134618830c2),(1429,p 0xa52818c6)] ?_
  decide +kernel

theorem step267996 : Forces 13 101 13 [1,8,0,0,6,5,0,2,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step408154 : Forces 13 101 15 [1,8,12,0,6,5,0,2,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step408155 : Forces 13 101 15 [1,8,12,14,6,5,0,2,0,10,3,4] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step408156 : Forces 13 101 15 [1,8,12,0,6,5,14,2,0,10,3,4] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step408157 : Forces 13 101 15 [1,8,12,0,6,5,0,2,14,10,3,4] [] Required := by
  refine priced 10000 [(667,p 0x992730839468c41852082902),(666,p 0x2641cc20e51a2906)] ?_
  decide +kernel

theorem step357557 : Forces 13 101 14 [1,8,12,0,6,5,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step408154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408155⟩, True.intro⟩, True.intro⟩, step408156⟩, True.intro⟩, step408157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267997 : Forces 13 101 13 [1,8,12,0,6,5,0,2,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step357557
  decide +kernel

theorem step267998 : Forces 13 101 13 [1,8,0,12,6,5,0,2,0,10,3,4] [] Required := by
  refine priced 10002 [(208,p 0x64c4a0b92730839441c834518828c2),(625,p 0x64c4a0990730839441c834518828c2),(209,p 0x64c4a0990730839441c834418820c2)] ?_
  decide +kernel

theorem step267999 : Forces 13 101 13 [1,8,0,0,6,5,12,2,0,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step268000 : Forces 13 101 13 [1,8,0,0,6,5,0,2,12,10,3,4] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step180065 : Forces 13 101 12 [1,8,0,0,6,5,0,2,0,10,3,4] [] Required := by
  refine splitGap ?_ step267996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267997⟩, step267998⟩, True.intro⟩, True.intro⟩, step267999⟩, True.intro⟩, step268000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112463 : Forces 13 101 11 [1,8,0,0,6,5,0,2,0,10,3,4] [] Required := by
  refine advance 4 6 ?_ step180065
  decide +kernel

theorem step59886 : Forces 13 101 10 [1,8,0,0,6,5,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step112458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112459⟩, step112460⟩, True.intro⟩, True.intro⟩, step112461⟩, True.intro⟩, step112462⟩, step112463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27896 : Forces 13 101 9 [1,8,0,0,6,5,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step59886
  decide +kernel

theorem step59887 : Forces 13 101 10 [1,0,8,0,6,5,0,2,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step268001 : Forces 13 101 13 [1,9,8,0,6,5,0,2,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step268002 : Forces 13 101 13 [1,9,8,12,6,5,0,2,0,0,3,4] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step268003 : Forces 13 101 13 [1,9,8,0,6,5,12,2,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step268004 : Forces 13 101 13 [1,9,8,0,6,5,0,2,12,0,3,4] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939478c41862083102),(271,p 0xc98a48c520992730939468c41852082902),(270,p 0xc98a48c520992730939468a41842082102),(270,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step357558 : Forces 13 101 14 [1,9,8,0,6,5,0,2,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step357559 : Forces 13 101 14 [1,9,8,13,6,5,0,2,0,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step357560 : Forces 13 101 14 [1,9,8,0,6,5,13,2,0,12,3,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step357561 : Forces 13 101 14 [1,9,8,0,6,5,0,2,13,12,3,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268005 : Forces 13 101 13 [1,9,8,0,6,5,0,2,0,12,3,4] [] Required := by
  refine splitGap ?_ step357558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357559⟩, True.intro⟩, True.intro⟩, step357560⟩, True.intro⟩, step357561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180066 : Forces 13 101 12 [1,9,8,0,6,5,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step268001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268002⟩, True.intro⟩, True.intro⟩, step268003⟩, True.intro⟩, step268004⟩, step268005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112464 : Forces 13 101 11 [1,9,8,0,6,5,0,2,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step180066
  decide +kernel

theorem step59888 : Forces 13 101 10 [1,9,8,0,6,5,0,2,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step112464
  decide +kernel

theorem step59889 : Forces 13 101 10 [1,0,8,9,6,5,0,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step59890 : Forces 13 101 10 [1,0,8,0,6,5,9,2,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step59891 : Forces 13 101 10 [1,0,8,0,6,5,0,2,9,0,3,4] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step59892 : Forces 13 101 10 [1,0,8,0,6,5,0,2,0,9,3,4] [] Required := by
  refine priced 9998 [(1034,p 0xc98941320e610728d1883122082),(345,p 0x992941120e610728d14830e1882),(690,p 0x1ce70a1082),(517,p 0xa1082)] ?_
  decide +kernel

theorem step27897 : Forces 13 101 9 [1,0,8,0,6,5,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step59887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59888⟩, True.intro⟩, step59889⟩, True.intro⟩, True.intro⟩, step59890⟩, True.intro⟩, step59891⟩, step59892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27898 : Forces 13 101 9 [1,0,0,8,6,5,0,2,0,0,3,4] [] Required := by
  refine priced 10000 [(118,p 0x32c98941524e610728839069a3082),(706,p 0x32c98941524e61072883906962882),(117,p 0x32c98941120e61072883906962882),(353,p 0xb52838a1082)] ?_
  decide +kernel

theorem step27899 : Forces 13 101 9 [1,0,0,0,6,5,8,2,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step27900 : Forces 13 101 9 [1,0,0,0,6,5,0,2,8,0,3,4] [] Required := by
  refine priced 10001 [(154,p 0x32629231482e49cc24e51e5962882),(769,p 0x32629231482649cc20e51e5962882),(154,p 0x32629231482649cc20e51a58e1882)] ?_
  decide +kernel

theorem step27901 : Forces 13 101 9 [1,0,0,0,6,5,0,2,0,8,3,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step12743 : Forces 13 101 8 [1,0,0,0,6,5,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step27895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27896⟩, step27897⟩, step27898⟩, True.intro⟩, True.intro⟩, step27899⟩, True.intro⟩, step27900⟩, step27901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5846 : Forces 13 101 7 [1,0,0,0,6,5,0,2,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12743
  decide +kernel

theorem step5847 : Forces 13 101 7 [1,0,0,0,0,5,6,2,0,0,3,4] [] Required := by
  refine priced 9999 [(476,p 0x659312818938c4989a689a3082),(476,p 0x194c94a069648e1882),(477,p 0x1925291238e1882)] ?_
  decide +kernel

theorem step5848 : Forces 13 101 7 [1,0,0,0,0,5,0,2,6,0,3,4] [] Required := by
  refine priced 80 [(1,p 0x64c524629064b3989a679a3082),(1,p 0x64c52462905ca3989a269a3082),(6,p 0x64c52462904c939889a6922082),(2,p 0x1238a1082),(5,p 0x38a1082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step5849 : Forces 13 101 7 [1,0,0,0,0,5,0,2,0,6,3,4] [] Required := by
  refine priced 20 [(1,p 0x3262504c839889a6922082),(1,p 0x3262504c839889a5922082),(1,p 0x264a5044839869648e1882),(1,p 0x839c69238a1082),(1,p 0x10840a1082)] ?_
  decide +kernel

theorem step2232 : Forces 13 101 6 [1,0,0,0,0,5,0,2,0,0,3,4] [] Required := by
  refine splitGap ?_ step5842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5843⟩, step5844⟩, step5845⟩, step5846⟩, True.intro⟩, step5847⟩, True.intro⟩, step5848⟩, step5849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2233 : Forces 13 101 6 [1,0,0,0,0,0,5,2,0,0,3,4] [] Required := by
  refine collision 6 8 10 12 7 ?_
  decide +kernel

theorem step2234 : Forces 13 101 6 [1,0,0,0,0,0,0,2,5,0,3,4] [] Required := by
  refine collision 7 9 10 12 7 ?_
  decide +kernel

theorem step2235 : Forces 13 101 6 [1,0,0,0,0,0,0,2,0,5,3,4] [] Required := by
  refine priced 10002 [(41,p 0x64c4a0aa289a6962882),(366,p 0x64c4a0aa289a6922082),(40,p 0x64c4a0aa289a5922082),(81,p 0x64c4a08a289a5922082),(570,p 0x64b4a08a289a5922082),(81,p 0x64b4a08a26964922082),(162,p 0x4c94a089e69638e1882),(854,p 0x89a59238a1082),(244,p 0x34b10840a1082)] ?_
  decide +kernel

end Pure13L101

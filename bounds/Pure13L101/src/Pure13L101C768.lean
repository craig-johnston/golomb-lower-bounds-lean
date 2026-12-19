import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31575 : Forces 13 101 9 [1,0,7,0,6,0,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step122436 : Forces 13 101 11 [1,8,7,0,6,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step122437 : Forces 13 101 11 [1,8,7,10,6,0,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step122438 : Forces 13 101 11 [1,8,7,0,6,10,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step195788 : Forces 13 101 12 [1,8,7,0,6,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step195789 : Forces 13 101 12 [1,8,7,11,6,0,10,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step284819 : Forces 13 101 13 [1,8,7,0,6,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284820 : Forces 13 101 13 [1,8,7,12,6,11,10,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step284821 : Forces 13 101 13 [1,8,7,0,6,11,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284822 : Forces 13 101 13 [1,8,7,0,6,11,10,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195790 : Forces 13 101 12 [1,8,7,0,6,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284821⟩, True.intro⟩, step284822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195791 : Forces 13 101 12 [1,8,7,0,6,0,10,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195792 : Forces 13 101 12 [1,8,7,0,6,0,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122439 : Forces 13 101 11 [1,8,7,0,6,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195789⟩, True.intro⟩, step195790⟩, True.intro⟩, step195791⟩, True.intro⟩, step195792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195793 : Forces 13 101 12 [1,8,7,0,6,0,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step195794 : Forces 13 101 12 [1,8,7,11,6,0,0,10,4,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699062873103186),(370,p 0x19314918a4134483143188)] ?_
  decide +kernel

theorem step284823 : Forces 13 101 13 [1,8,7,0,6,11,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step284824 : Forces 13 101 13 [1,8,7,12,6,11,0,10,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step366446 : Forces 13 101 14 [1,8,7,0,6,11,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366447 : Forces 13 101 14 [1,8,7,13,6,11,12,10,4,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step366448 : Forces 13 101 14 [1,8,7,0,6,11,12,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284825 : Forces 13 101 13 [1,8,7,0,6,11,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284826 : Forces 13 101 13 [1,8,7,0,6,11,0,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195795 : Forces 13 101 12 [1,8,7,0,6,11,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284824⟩, True.intro⟩, True.intro⟩, step284825⟩, True.intro⟩, True.intro⟩, step284826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284827 : Forces 13 101 13 [1,8,7,0,6,0,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284828 : Forces 13 101 13 [1,8,7,12,6,0,11,10,4,0,2,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step366449 : Forces 13 101 14 [1,8,7,0,6,12,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366450 : Forces 13 101 14 [1,8,7,13,6,12,11,10,4,0,2,3] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step366451 : Forces 13 101 14 [1,8,7,0,6,12,11,10,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284829 : Forces 13 101 13 [1,8,7,0,6,12,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284830 : Forces 13 101 13 [1,8,7,0,6,0,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195796 : Forces 13 101 12 [1,8,7,0,6,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284828⟩, True.intro⟩, step284829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195797 : Forces 13 101 12 [1,8,7,0,6,0,0,10,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122440 : Forces 13 101 11 [1,8,7,0,6,0,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195794⟩, True.intro⟩, step195795⟩, step195796⟩, True.intro⟩, True.intro⟩, step195797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122441 : Forces 13 101 11 [1,8,7,0,6,0,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66856 : Forces 13 101 10 [1,8,7,0,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122437⟩, True.intro⟩, step122438⟩, step122439⟩, step122440⟩, True.intro⟩, step122441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31576 : Forces 13 101 9 [1,8,7,0,6,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66856
  decide +kernel

theorem step31577 : Forces 13 101 9 [1,0,7,8,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step66857 : Forces 13 101 10 [1,0,7,0,6,8,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step195798 : Forces 13 101 12 [1,9,7,0,6,8,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step195799 : Forces 13 101 12 [1,9,7,11,6,8,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step284831 : Forces 13 101 13 [1,9,7,0,6,8,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284832 : Forces 13 101 13 [1,9,7,12,6,8,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step284833 : Forces 13 101 13 [1,9,7,0,6,8,11,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step284834 : Forces 13 101 13 [1,9,7,0,6,8,11,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195800 : Forces 13 101 12 [1,9,7,0,6,8,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284833⟩, True.intro⟩, step284834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284835 : Forces 13 101 13 [1,9,7,0,6,8,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step284836 : Forces 13 101 13 [1,9,7,12,6,8,0,11,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step366452 : Forces 13 101 14 [1,9,7,0,6,8,12,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366453 : Forces 13 101 14 [1,9,7,13,6,8,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step366454 : Forces 13 101 14 [1,9,7,0,6,8,12,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284837 : Forces 13 101 13 [1,9,7,0,6,8,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284838 : Forces 13 101 13 [1,9,7,0,6,8,0,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195801 : Forces 13 101 12 [1,9,7,0,6,8,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284836⟩, True.intro⟩, True.intro⟩, step284837⟩, True.intro⟩, True.intro⟩, step284838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195802 : Forces 13 101 12 [1,9,7,0,6,8,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122442 : Forces 13 101 11 [1,9,7,0,6,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195799⟩, True.intro⟩, True.intro⟩, step195800⟩, step195801⟩, True.intro⟩, step195802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66858 : Forces 13 101 10 [1,9,7,0,6,8,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122442
  decide +kernel

theorem step66859 : Forces 13 101 10 [1,0,7,9,6,8,0,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step122443 : Forces 13 101 11 [1,0,7,0,6,8,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122444 : Forces 13 101 11 [1,10,7,0,6,8,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step122445 : Forces 13 101 11 [1,0,7,10,6,8,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step122446 : Forces 13 101 11 [1,0,7,0,6,8,9,10,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step122447 : Forces 13 101 11 [1,0,7,0,6,8,9,0,4,10,2,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step66860 : Forces 13 101 10 [1,0,7,0,6,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122444⟩, True.intro⟩, step122445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122446⟩, True.intro⟩, step122447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66861 : Forces 13 101 10 [1,0,7,0,6,8,0,9,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step66862 : Forces 13 101 10 [1,0,7,0,6,8,0,0,4,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31578 : Forces 13 101 9 [1,0,7,0,6,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66858⟩, True.intro⟩, step66859⟩, True.intro⟩, True.intro⟩, step66860⟩, step66861⟩, True.intro⟩, step66862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66863 : Forces 13 101 10 [1,0,7,0,6,0,8,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step195803 : Forces 13 101 12 [1,9,7,0,6,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step195804 : Forces 13 101 12 [1,9,7,11,6,0,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step195805 : Forces 13 101 12 [1,9,7,0,6,11,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step284839 : Forces 13 101 13 [1,9,7,0,6,0,8,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284840 : Forces 13 101 13 [1,9,7,12,6,0,8,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step366455 : Forces 13 101 14 [1,9,7,0,6,12,8,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366456 : Forces 13 101 14 [1,9,7,13,6,12,8,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step366457 : Forces 13 101 14 [1,9,7,0,6,12,8,11,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284841 : Forces 13 101 13 [1,9,7,0,6,12,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284842 : Forces 13 101 13 [1,9,7,0,6,0,8,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195806 : Forces 13 101 12 [1,9,7,0,6,0,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284840⟩, True.intro⟩, step284841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195807 : Forces 13 101 12 [1,9,7,0,6,0,8,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122448 : Forces 13 101 11 [1,9,7,0,6,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195804⟩, True.intro⟩, step195805⟩, True.intro⟩, step195806⟩, True.intro⟩, step195807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66864 : Forces 13 101 10 [1,9,7,0,6,0,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122448
  decide +kernel

theorem step66865 : Forces 13 101 10 [1,0,7,9,6,0,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step122449 : Forces 13 101 11 [1,0,7,0,6,9,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122450 : Forces 13 101 11 [1,10,7,0,6,9,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step122451 : Forces 13 101 11 [1,0,7,10,6,9,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step122452 : Forces 13 101 11 [1,0,7,0,6,9,8,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122453 : Forces 13 101 11 [1,0,7,0,6,9,8,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66866 : Forces 13 101 10 [1,0,7,0,6,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122450⟩, True.intro⟩, step122451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122452⟩, True.intro⟩, step122453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66867 : Forces 13 101 10 [1,0,7,0,6,0,8,9,4,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66868 : Forces 13 101 10 [1,0,7,0,6,0,8,0,4,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31579 : Forces 13 101 9 [1,0,7,0,6,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66864⟩, True.intro⟩, step66865⟩, True.intro⟩, step66866⟩, True.intro⟩, step66867⟩, True.intro⟩, step66868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31580 : Forces 13 101 9 [1,0,7,0,6,0,0,8,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826990628d1883162882),(1,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step31581 : Forces 13 101 9 [1,0,7,0,6,0,0,0,4,8,2,3] [] Required := by
  refine priced 10000 [(833,p 0xba678e628d14830e1882),(1250,p 0x9a278c628b14830e1882),(417,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step14277 : Forces 13 101 8 [1,0,7,0,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31576⟩, True.intro⟩, step31577⟩, True.intro⟩, step31578⟩, step31579⟩, step31580⟩, True.intro⟩, step31581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31582 : Forces 13 101 9 [1,0,0,7,6,0,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step122454 : Forces 13 101 11 [1,8,0,7,6,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step122455 : Forces 13 101 11 [1,8,10,7,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step195808 : Forces 13 101 12 [1,8,0,7,6,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195809 : Forces 13 101 12 [1,8,11,7,6,10,0,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step284843 : Forces 13 101 13 [1,8,0,7,6,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284844 : Forces 13 101 13 [1,8,12,7,6,10,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step284845 : Forces 13 101 13 [1,8,0,7,6,10,11,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step284846 : Forces 13 101 13 [1,8,0,7,6,10,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195810 : Forces 13 101 12 [1,8,0,7,6,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284845⟩, True.intro⟩, step284846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195811 : Forces 13 101 12 [1,8,0,7,6,10,0,11,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c834518828c2),(638,p 0xc98a48c520992730839439c834518828c2),(213,p 0x64c52462904c839841ca2c418820c2)] ?_
  decide +kernel

theorem step195812 : Forces 13 101 12 [1,8,0,7,6,10,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122456 : Forces 13 101 11 [1,8,0,7,6,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195810⟩, step195811⟩, True.intro⟩, step195812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195813 : Forces 13 101 12 [1,8,0,7,6,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195814 : Forces 13 101 12 [1,8,11,7,6,0,10,0,4,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step284847 : Forces 13 101 13 [1,8,0,7,6,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284848 : Forces 13 101 13 [1,8,12,7,6,11,10,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step284849 : Forces 13 101 13 [1,8,0,7,6,11,10,12,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c5205a8e34518828c2),(638,p 0x64c524629034518828c2),(213,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step284850 : Forces 13 101 13 [1,8,0,7,6,11,10,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195815 : Forces 13 101 12 [1,8,0,7,6,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284849⟩, True.intro⟩, step284850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195816 : Forces 13 101 12 [1,8,0,7,6,0,10,11,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step195817 : Forces 13 101 12 [1,8,0,7,6,0,10,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step122457 : Forces 13 101 11 [1,8,0,7,6,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195814⟩, True.intro⟩, True.intro⟩, step195815⟩, True.intro⟩, step195816⟩, True.intro⟩, step195817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122458 : Forces 13 101 11 [1,8,0,7,6,0,0,10,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step122459 : Forces 13 101 11 [1,8,0,7,6,0,0,0,4,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x65344731439882c518828c2),(1,p 0x44f34631418c6),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step66869 : Forces 13 101 10 [1,8,0,7,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122455⟩, True.intro⟩, True.intro⟩, step122456⟩, step122457⟩, step122458⟩, True.intro⟩, step122459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31583 : Forces 13 101 9 [1,8,0,7,6,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66869
  decide +kernel

theorem step31584 : Forces 13 101 9 [1,0,8,7,6,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step31585 : Forces 13 101 9 [1,0,0,7,6,8,0,0,4,0,2,3] [] Required := by
  refine priced 9997 [(952,p 0x32629265324e61072873906962882),(238,p 0x1931492678e730739448a1082),(715,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66870 : Forces 13 101 10 [1,0,0,7,6,0,8,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step195818 : Forces 13 101 12 [1,9,0,7,6,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195819 : Forces 13 101 12 [1,9,11,7,6,0,8,0,4,0,2,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step284851 : Forces 13 101 13 [1,9,0,7,6,11,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284852 : Forces 13 101 13 [1,9,12,7,6,11,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step284853 : Forces 13 101 13 [1,9,0,7,6,11,8,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step284854 : Forces 13 101 13 [1,9,0,7,6,11,8,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195820 : Forces 13 101 12 [1,9,0,7,6,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284853⟩, True.intro⟩, step284854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195821 : Forces 13 101 12 [1,9,0,7,6,0,8,11,4,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step195822 : Forces 13 101 12 [1,9,0,7,6,0,8,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step122460 : Forces 13 101 11 [1,9,0,7,6,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195819⟩, True.intro⟩, True.intro⟩, step195820⟩, True.intro⟩, step195821⟩, True.intro⟩, step195822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66871 : Forces 13 101 10 [1,9,0,7,6,0,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122460
  decide +kernel

theorem step66872 : Forces 13 101 10 [1,0,9,7,6,0,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66873 : Forces 13 101 10 [1,0,0,7,6,9,8,0,4,0,2,3] [] Required := by
  refine priced 41 [(1,p 0x19314932620e290612828941079a3082),(4,p 0x64c524a9283884185922082)] ?_
  decide +kernel

theorem step66874 : Forces 13 101 10 [1,0,0,7,6,0,8,9,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step66875 : Forces 13 101 10 [1,0,0,7,6,0,8,0,4,9,2,3] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step31586 : Forces 13 101 9 [1,0,0,7,6,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66871⟩, step66872⟩, True.intro⟩, True.intro⟩, step66873⟩, True.intro⟩, step66874⟩, True.intro⟩, step66875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31587 : Forces 13 101 9 [1,0,0,7,6,0,0,8,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step31588 : Forces 13 101 9 [1,0,0,7,6,0,0,0,4,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step14278 : Forces 13 101 8 [1,0,0,7,6,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31583⟩, step31584⟩, True.intro⟩, True.intro⟩, step31585⟩, step31586⟩, step31587⟩, True.intro⟩, step31588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31589 : Forces 13 101 9 [1,0,0,0,6,7,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step122461 : Forces 13 101 11 [1,8,0,0,6,7,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step195823 : Forces 13 101 12 [1,8,10,0,6,7,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step195824 : Forces 13 101 12 [1,8,10,11,6,7,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step195825 : Forces 13 101 12 [1,8,10,0,6,7,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step284855 : Forces 13 101 13 [1,8,10,0,6,7,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step284856 : Forces 13 101 13 [1,8,10,12,6,7,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step284857 : Forces 13 101 13 [1,8,10,0,6,7,12,11,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284858 : Forces 13 101 13 [1,8,10,0,6,7,0,11,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195826 : Forces 13 101 12 [1,8,10,0,6,7,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284856⟩, True.intro⟩, True.intro⟩, step284857⟩, True.intro⟩, True.intro⟩, step284858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195827 : Forces 13 101 12 [1,8,10,0,6,7,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122462 : Forces 13 101 11 [1,8,10,0,6,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195824⟩, True.intro⟩, True.intro⟩, step195825⟩, step195826⟩, True.intro⟩, step195827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195828 : Forces 13 101 12 [1,8,0,10,6,7,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195829 : Forces 13 101 12 [1,8,11,10,6,7,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step284859 : Forces 13 101 13 [1,8,0,10,6,7,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284860 : Forces 13 101 13 [1,8,12,10,6,7,11,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step284861 : Forces 13 101 13 [1,8,0,10,6,7,11,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284862 : Forces 13 101 13 [1,8,0,10,6,7,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step195830 : Forces 13 101 12 [1,8,0,10,6,7,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284861⟩, True.intro⟩, step284862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284863 : Forces 13 101 13 [1,8,0,10,6,7,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284864 : Forces 13 101 13 [1,8,12,10,6,7,0,11,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step284865 : Forces 13 101 13 [1,8,0,10,6,7,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step284866 : Forces 13 101 13 [1,8,0,10,6,7,0,11,4,12,2,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step195831 : Forces 13 101 12 [1,8,0,10,6,7,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284865⟩, True.intro⟩, True.intro⟩, step284866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195832 : Forces 13 101 12 [1,8,0,10,6,7,0,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122463 : Forces 13 101 11 [1,8,0,10,6,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195830⟩, step195831⟩, True.intro⟩, step195832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195833 : Forces 13 101 12 [1,8,0,0,6,7,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step284867 : Forces 13 101 13 [1,8,11,0,6,7,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284868 : Forces 13 101 13 [1,8,11,12,6,7,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step412867 : Forces 13 101 15 [1,8,11,0,6,7,10,12,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412868 : Forces 13 101 15 [1,8,11,14,6,7,10,12,4,0,2,3] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step412869 : Forces 13 101 15 [1,8,11,0,6,7,10,12,4,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step366458 : Forces 13 101 14 [1,8,11,0,6,7,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step412867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284869 : Forces 13 101 13 [1,8,11,0,6,7,10,12,4,0,2,3] [] Required := by
  refine advance 4 6 ?_ step366458
  decide +kernel

theorem step284870 : Forces 13 101 13 [1,8,11,0,6,7,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195834 : Forces 13 101 12 [1,8,11,0,6,7,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284869⟩, True.intro⟩, step284870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195835 : Forces 13 101 12 [1,8,0,11,6,7,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step284871 : Forces 13 101 13 [1,8,0,0,6,7,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284872 : Forces 13 101 13 [1,8,12,0,6,7,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step284873 : Forces 13 101 13 [1,8,0,12,6,7,10,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step284874 : Forces 13 101 13 [1,8,0,0,6,7,10,11,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195836 : Forces 13 101 12 [1,8,0,0,6,7,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284872⟩, step284873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195837 : Forces 13 101 12 [1,8,0,0,6,7,10,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122464 : Forces 13 101 11 [1,8,0,0,6,7,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195834⟩, step195835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195836⟩, True.intro⟩, step195837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195838 : Forces 13 101 12 [1,8,0,0,6,7,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step284875 : Forces 13 101 13 [1,8,11,0,6,7,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step284876 : Forces 13 101 13 [1,8,11,12,6,7,0,10,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step284877 : Forces 13 101 13 [1,8,11,0,6,7,12,10,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step284878 : Forces 13 101 13 [1,8,11,0,6,7,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195839 : Forces 13 101 12 [1,8,11,0,6,7,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284876⟩, True.intro⟩, True.intro⟩, step284877⟩, True.intro⟩, True.intro⟩, step284878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195840 : Forces 13 101 12 [1,8,0,11,6,7,0,10,4,0,2,3] [] Required := by
  refine priced 10002 [(426,p 0xc98a48c520a92730939439c834518828c2),(425,p 0xc98a48c520992730839439c834518828c2),(213,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step284879 : Forces 13 101 13 [1,8,0,0,6,7,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284880 : Forces 13 101 13 [1,8,12,0,6,7,11,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step284881 : Forces 13 101 13 [1,8,0,12,6,7,11,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step284882 : Forces 13 101 13 [1,8,0,0,6,7,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195841 : Forces 13 101 12 [1,8,0,0,6,7,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284880⟩, step284881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195842 : Forces 13 101 12 [1,8,0,0,6,7,0,10,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122465 : Forces 13 101 11 [1,8,0,0,6,7,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195839⟩, step195840⟩, True.intro⟩, True.intro⟩, step195841⟩, True.intro⟩, True.intro⟩, step195842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122466 : Forces 13 101 11 [1,8,0,0,6,7,0,0,4,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step66876 : Forces 13 101 10 [1,8,0,0,6,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122462⟩, step122463⟩, True.intro⟩, True.intro⟩, step122464⟩, step122465⟩, True.intro⟩, step122466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31590 : Forces 13 101 9 [1,8,0,0,6,7,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66876
  decide +kernel

theorem step66877 : Forces 13 101 10 [1,0,8,0,6,7,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step195843 : Forces 13 101 12 [1,9,8,0,6,7,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step195844 : Forces 13 101 12 [1,9,8,11,6,7,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step195845 : Forces 13 101 12 [1,9,8,0,6,7,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step284883 : Forces 13 101 13 [1,9,8,0,6,7,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step284884 : Forces 13 101 13 [1,9,8,12,6,7,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step412870 : Forces 13 101 15 [1,9,8,0,6,7,12,11,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412871 : Forces 13 101 15 [1,9,8,14,6,7,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step412872 : Forces 13 101 15 [1,9,8,0,6,7,12,11,4,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step366459 : Forces 13 101 14 [1,9,8,0,6,7,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step412870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284885 : Forces 13 101 13 [1,9,8,0,6,7,12,11,4,0,2,3] [] Required := by
  refine advance 4 6 ?_ step366459
  decide +kernel

theorem step284886 : Forces 13 101 13 [1,9,8,0,6,7,0,11,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195846 : Forces 13 101 12 [1,9,8,0,6,7,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284884⟩, True.intro⟩, True.intro⟩, step284885⟩, True.intro⟩, True.intro⟩, step284886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195847 : Forces 13 101 12 [1,9,8,0,6,7,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122467 : Forces 13 101 11 [1,9,8,0,6,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195844⟩, True.intro⟩, True.intro⟩, step195845⟩, step195846⟩, True.intro⟩, step195847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66878 : Forces 13 101 10 [1,9,8,0,6,7,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122467
  decide +kernel

theorem step66879 : Forces 13 101 10 [1,0,8,9,6,7,0,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step122468 : Forces 13 101 11 [1,0,8,0,6,7,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step284887 : Forces 13 101 13 [1,10,8,0,6,7,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284888 : Forces 13 101 13 [1,10,8,12,6,7,9,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step284889 : Forces 13 101 13 [1,10,8,0,6,7,9,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step284890 : Forces 13 101 13 [1,10,8,0,6,7,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195848 : Forces 13 101 12 [1,10,8,0,6,7,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284889⟩, True.intro⟩, step284890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122469 : Forces 13 101 11 [1,10,8,0,6,7,9,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step195848
  decide +kernel

theorem step122470 : Forces 13 101 11 [1,0,8,10,6,7,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step122471 : Forces 13 101 11 [1,0,8,0,6,7,9,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122472 : Forces 13 101 11 [1,0,8,0,6,7,9,0,4,10,2,3] [] Required := by
  refine collision 5 7 8 11 16 ?_
  decide +kernel

theorem step66880 : Forces 13 101 10 [1,0,8,0,6,7,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122469⟩, True.intro⟩, step122470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122471⟩, True.intro⟩, step122472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66881 : Forces 13 101 10 [1,0,8,0,6,7,0,9,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step66882 : Forces 13 101 10 [1,0,8,0,6,7,0,0,4,9,2,3] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step31591 : Forces 13 101 9 [1,0,8,0,6,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66878⟩, True.intro⟩, step66879⟩, True.intro⟩, True.intro⟩, step66880⟩, step66881⟩, True.intro⟩, step66882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31592 : Forces 13 101 9 [1,0,0,8,6,7,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(417,p 0x32629265324e61272873906962882),(416,p 0x32629265324e61072873906962882),(417,p 0x1931492688e730739448e1882),(417,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66883 : Forces 13 101 10 [1,0,0,0,6,7,8,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step195849 : Forces 13 101 12 [1,9,0,0,6,7,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195850 : Forces 13 101 12 [1,9,11,0,6,7,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step284891 : Forces 13 101 13 [1,9,0,11,6,7,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284892 : Forces 13 101 13 [1,9,12,11,6,7,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step284893 : Forces 13 101 13 [1,9,0,11,6,7,8,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step284894 : Forces 13 101 13 [1,9,0,11,6,7,8,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195851 : Forces 13 101 12 [1,9,0,11,6,7,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284893⟩, True.intro⟩, step284894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195852 : Forces 13 101 12 [1,9,0,0,6,7,8,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step195853 : Forces 13 101 12 [1,9,0,0,6,7,8,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122473 : Forces 13 101 11 [1,9,0,0,6,7,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195850⟩, step195851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195852⟩, True.intro⟩, step195853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66884 : Forces 13 101 10 [1,9,0,0,6,7,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122473
  decide +kernel

theorem step122474 : Forces 13 101 11 [1,0,9,0,6,7,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step284895 : Forces 13 101 13 [1,10,9,0,6,7,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284896 : Forces 13 101 13 [1,10,9,12,6,7,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step284897 : Forces 13 101 13 [1,10,9,0,6,7,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step284898 : Forces 13 101 13 [1,10,9,0,6,7,8,0,4,12,2,3] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step195854 : Forces 13 101 12 [1,10,9,0,6,7,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284897⟩, True.intro⟩, step284898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122475 : Forces 13 101 11 [1,10,9,0,6,7,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step195854
  decide +kernel

theorem step122476 : Forces 13 101 11 [1,0,9,10,6,7,8,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122477 : Forces 13 101 11 [1,0,9,0,6,7,8,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122478 : Forces 13 101 11 [1,0,9,0,6,7,8,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66885 : Forces 13 101 10 [1,0,9,0,6,7,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122475⟩, True.intro⟩, step122476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122477⟩, True.intro⟩, step122478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66886 : Forces 13 101 10 [1,0,0,9,6,7,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step66887 : Forces 13 101 10 [1,0,0,0,6,7,8,9,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step66888 : Forces 13 101 10 [1,0,0,0,6,7,8,0,4,9,2,3] [] Required := by
  refine collision 5 7 8 11 15 ?_
  decide +kernel

theorem step31593 : Forces 13 101 9 [1,0,0,0,6,7,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66884⟩, step66885⟩, step66886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66887⟩, True.intro⟩, step66888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31594 : Forces 13 101 9 [1,0,0,0,6,7,0,8,4,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x32629231482649cc24e51e6962882),(278,p 0x32629231482649cc24e51e6922082),(555,p 0x32629231482649cc20e51a6922082),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step31595 : Forces 13 101 9 [1,0,0,0,6,7,0,0,4,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step14279 : Forces 13 101 8 [1,0,0,0,6,7,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31590⟩, step31591⟩, step31592⟩, True.intro⟩, True.intro⟩, step31593⟩, step31594⟩, True.intro⟩, step31595⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

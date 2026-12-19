import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3783 : Forces 13 101 6 [2,0,0,0,1,0,0,4,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d320c51e5962882),(1,p 0x32cb24a504d11cc51a4922082),(1,p 0x32ca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step9675 : Forces 13 101 7 [2,5,0,0,1,0,0,4,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step9676 : Forces 13 101 7 [2,5,6,0,1,0,0,4,0,0,0,3] [] Required := by
  refine priced 10002 [(333,p 0xcb2c9894154c931468c41852082902),(534,p 0xcb2c98941544831468c41852082902),(133,p 0xcb2a94941344831468c41852082902),(667,p 0x64a52889a318a),(1200,p 0x5ad6)] ?_
  decide +kernel

theorem step9677 : Forces 13 101 7 [2,5,0,6,1,0,0,4,0,0,0,3] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9678 : Forces 13 101 7 [2,5,0,0,1,6,0,4,0,0,0,3] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step9679 : Forces 13 101 7 [2,5,0,0,1,0,6,4,0,0,0,3] [] Required := by
  refine priced 9998 [(538,p 0xcb2c98940c49c992629134518828c2),(154,p 0xcb2c94940a49c890628f2c518828c2),(154,p 0xcb2b94940949c890628d2c518828c2),(308,p 0x196494a478e628b1c318818c2),(461,p 0x19294a0e18c4)] ?_
  decide +kernel

theorem step9680 : Forces 13 101 7 [2,5,0,0,1,0,0,4,6,0,0,3] [] Required := by
  refine priced 10001 [(119,p 0xcb26292314832a92629334618830c2),(60,p 0xcb2629231482a992628f34618830c2),(758,p 0xcb2629231482a990628d2c518828c2),(90,p 0x65729492688c628b24418820c2),(163,p 0xc5ac78c63091c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9681 : Forces 13 101 7 [2,5,0,0,1,0,0,4,0,6,0,3] [] Required := by
  refine priced 9998 [(769,p 0xc98b51931282a890628f34518828c2),(769,p 0xc98b51525282278e628b1c318818c2),(770,p 0x5ad6)] ?_
  decide +kernel

theorem step48325 : Forces 13 101 9 [2,5,0,0,1,0,0,4,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164782 : Forces 13 101 11 [2,5,8,0,1,0,0,4,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step164783 : Forces 13 101 11 [2,5,8,10,1,0,0,4,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step164784 : Forces 13 101 11 [2,5,8,0,1,10,0,4,0,0,6,3] [] Required := by
  refine priced 9999 [(588,p 0x1964c4a0a92730939478c41862083102),(588,p 0xca64a504473982908),(589,p 0x32992940839c2908),(588,p 0x5494a439ce)] ?_
  decide +kernel

theorem step252000 : Forces 13 101 12 [2,5,8,0,1,0,10,4,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252001 : Forces 13 101 12 [2,5,8,11,1,0,10,4,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252002 : Forces 13 101 12 [2,5,8,0,1,11,10,4,0,0,6,3] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step252003 : Forces 13 101 12 [2,5,8,0,1,0,10,4,11,0,6,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step252004 : Forces 13 101 12 [2,5,8,0,1,0,10,4,0,11,6,3] [] Required := by
  refine priced 10003 [(667,p 0x64c4a0524e44831468a41852082902),(1333,p 0x264a503c63142908),(667,p 0x4a523463142908)] ?_
  decide +kernel

theorem step164785 : Forces 13 101 11 [2,5,8,0,1,0,10,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step252000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252001⟩, True.intro⟩, step252002⟩, True.intro⟩, True.intro⟩, step252003⟩, step252004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164786 : Forces 13 101 11 [2,5,8,0,1,0,0,4,10,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step164787 : Forces 13 101 11 [2,5,8,0,1,0,0,4,0,10,6,3] [] Required := by
  refine priced 10000 [(769,p 0xc98941344831468a41852082902),(1539,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step98729 : Forces 13 101 10 [2,5,8,0,1,0,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step164782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164783⟩, True.intro⟩, step164784⟩, step164785⟩, True.intro⟩, step164786⟩, step164787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48326 : Forces 13 101 9 [2,5,8,0,1,0,0,4,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step98729
  decide +kernel

theorem step48327 : Forces 13 101 9 [2,5,0,8,1,0,0,4,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step48328 : Forces 13 101 9 [2,5,0,0,1,8,0,4,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step164788 : Forces 13 101 11 [2,5,0,0,1,0,8,4,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252005 : Forces 13 101 12 [2,5,10,0,1,0,8,4,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252006 : Forces 13 101 12 [2,5,10,11,1,0,8,4,0,0,6,3] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step252007 : Forces 13 101 12 [2,5,10,0,1,11,8,4,0,0,6,3] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step252008 : Forces 13 101 12 [2,5,10,0,1,0,8,4,11,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step252009 : Forces 13 101 12 [2,5,10,0,1,0,8,4,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step164789 : Forces 13 101 11 [2,5,10,0,1,0,8,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step252005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252006⟩, True.intro⟩, step252007⟩, True.intro⟩, True.intro⟩, step252008⟩, step252009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164790 : Forces 13 101 11 [2,5,0,10,1,0,8,4,0,0,6,3] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a05a4e4c8314418834618828c2),(435,p 0x1964c4a04a4e44831439882c518828c2),(434,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step164791 : Forces 13 101 11 [2,5,0,0,1,10,8,4,0,0,6,3] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164792 : Forces 13 101 11 [2,5,0,0,1,0,8,4,10,0,6,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step252010 : Forces 13 101 12 [2,5,0,0,1,0,8,4,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252011 : Forces 13 101 12 [2,5,11,0,1,0,8,4,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step252012 : Forces 13 101 12 [2,5,0,11,1,0,8,4,0,10,6,3] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step252013 : Forces 13 101 12 [2,5,0,0,1,11,8,4,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step252014 : Forces 13 101 12 [2,5,0,0,1,0,8,4,11,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step164793 : Forces 13 101 11 [2,5,0,0,1,0,8,4,0,10,6,3] [] Required := by
  refine splitGap ?_ step252010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252011⟩, step252012⟩, True.intro⟩, step252013⟩, True.intro⟩, True.intro⟩, step252014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98730 : Forces 13 101 10 [2,5,0,0,1,0,8,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step164788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164789⟩, step164790⟩, True.intro⟩, step164791⟩, True.intro⟩, True.intro⟩, step164792⟩, step164793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48329 : Forces 13 101 9 [2,5,0,0,1,0,8,4,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step98730
  decide +kernel

theorem step48330 : Forces 13 101 9 [2,5,0,0,1,0,0,4,8,0,6,3] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step164794 : Forces 13 101 11 [2,5,0,0,1,0,0,4,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164795 : Forces 13 101 11 [2,5,10,0,1,0,0,4,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step164796 : Forces 13 101 11 [2,5,0,10,1,0,0,4,0,8,6,3] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step348290 : Forces 13 101 13 [2,5,0,0,1,10,0,4,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348291 : Forces 13 101 13 [2,5,12,0,1,10,0,4,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step348292 : Forces 13 101 13 [2,5,0,12,1,10,0,4,0,8,6,3] [] Required := by
  refine priced 125 [(8,p 0x64c4a0a94730939441c834618830c2),(2,p 0x64c4a0990730839439c834618830c2),(1,p 0x2a4a5044839839ca24418818c2)] ?_
  decide +kernel

theorem step348293 : Forces 13 101 13 [2,5,0,0,1,10,12,4,0,8,6,3] [] Required := by
  refine priced 16 [(1,p 0x64c4a0524e252612929134518828c2),(2,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step348294 : Forces 13 101 13 [2,5,0,0,1,10,0,4,12,8,6,3] [] Required := by
  refine priced 10002 [(75,p 0x1524e610728f34518828c2),(298,p 0x1524e610728f2c518828c2),(75,p 0x1324e610728f2c518828c2),(74,p 0x1320e610728f2c518828c2),(299,p 0x1320e610728d2c518828c2),(75,p 0x1120e610728d2c518818c2),(149,p 0x111ce60e728d1c318818c2),(373,p 0x111ce60e728b1c318818c2),(149,p 0x78e730b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step252015 : Forces 13 101 12 [2,5,0,0,1,10,0,4,0,8,6,3] [] Required := by
  refine splitGap ?_ step348290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348291⟩, step348292⟩, True.intro⟩, True.intro⟩, step348293⟩, True.intro⟩, step348294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164797 : Forces 13 101 11 [2,5,0,0,1,10,0,4,0,8,6,3] [] Required := by
  refine advance 4 6 ?_ step252015
  decide +kernel

theorem step164798 : Forces 13 101 11 [2,5,0,0,1,0,10,4,0,8,6,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step164799 : Forces 13 101 11 [2,5,0,0,1,0,0,4,10,8,6,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step98731 : Forces 13 101 10 [2,5,0,0,1,0,0,4,0,8,6,3] [] Required := by
  refine splitGap ?_ step164794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164795⟩, step164796⟩, True.intro⟩, step164797⟩, step164798⟩, True.intro⟩, step164799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48331 : Forces 13 101 9 [2,5,0,0,1,0,0,4,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step98731
  decide +kernel

theorem step21154 : Forces 13 101 8 [2,5,0,0,1,0,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step48325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48326⟩, step48327⟩, True.intro⟩, step48328⟩, step48329⟩, True.intro⟩, step48330⟩, step48331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9682 : Forces 13 101 7 [2,5,0,0,1,0,0,4,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step21154
  decide +kernel

theorem step3784 : Forces 13 101 6 [2,5,0,0,1,0,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step9675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9676⟩, step9677⟩, True.intro⟩, step9678⟩, step9679⟩, True.intro⟩, step9680⟩, step9681⟩, step9682⟩, True.intro⟩
  decide +kernel

theorem step3785 : Forces 13 101 6 [2,0,5,0,1,0,0,4,0,0,0,3] [] Required := by
  refine priced 10003 [(208,p 0x1965931282a992628f1883162882),(70,p 0x1965931282a890628d1883162882),(278,p 0x19659312826890628d1883162882),(347,p 0x196592d2826890628d1483162882),(278,p 0x19655252826890628b14830e1882),(416,p 0xcae4a5244d18c50e1882)] ?_
  decide +kernel

theorem step3786 : Forces 13 101 6 [2,0,0,5,1,0,0,4,0,0,0,3] [] Required := by
  refine priced 10003 [(526,p 0x1965931282a99062883106962882),(527,p 0x196592d282689062873105962882),(526,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step3787 : Forces 13 101 6 [2,0,0,0,1,5,0,4,0,0,0,3] [] Required := by
  refine priced 10003 [(170,p 0x1965931283251cc28e52279a3082),(512,p 0x1965931282a51cc24e52269a3082),(57,p 0x1965931282649cc20e51a58e1882),(56,p 0x195494a438a1082),(1307,p 0x64a52838a1082),(114,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step3788 : Forces 13 101 6 [2,0,0,0,1,0,5,4,0,0,0,3] [] Required := by
  refine priced 9999 [(96,p 0x19659312818939524c52289e3882),(577,p 0x19659312818939324c5227962882),(48,p 0x19655292814939120c51e5962882),(48,p 0x19655252812939120c5165922082),(1106,p 0x64a52838a1082),(240,p 0x5ca52838a1082),(433,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step3789 : Forces 13 101 6 [2,0,0,0,1,0,0,4,5,0,0,3] [] Required := by
  refine priced 10003 [(526,p 0x1964c524629055324c51e5962882),(527,p 0x1964c52462904d320c51a5962882),(175,p 0x62d634631438e1882)] ?_
  decide +kernel

theorem step3790 : Forces 13 101 6 [2,0,0,0,1,0,0,4,0,5,0,3] [] Required := by
  refine priced 9998 [(769,p 0x19316a32625055120c51e6962882),(769,p 0x19316a2a4a5044f1cc51638e1882),(770,p 0xb5ac1084)] ?_
  decide +kernel

theorem step9683 : Forces 13 101 7 [2,0,0,0,1,0,0,4,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step9684 : Forces 13 101 7 [2,6,0,0,1,0,0,4,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step21155 : Forces 13 101 8 [2,0,6,0,1,0,0,4,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step164800 : Forces 13 101 11 [2,7,6,0,1,0,0,4,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step164801 : Forces 13 101 11 [2,7,6,10,1,0,0,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step164802 : Forces 13 101 11 [2,7,6,0,1,10,0,4,0,0,5,3] [] Required := by
  refine priced 9999 [(588,p 0x1964c4a0a92730939478c41862083102),(588,p 0xca64a504473982908),(589,p 0x32992940839c2908),(588,p 0x5494a439ce)] ?_
  decide +kernel

theorem step252016 : Forces 13 101 12 [2,7,6,0,1,0,10,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252017 : Forces 13 101 12 [2,7,6,11,1,0,10,4,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252018 : Forces 13 101 12 [2,7,6,0,1,11,10,4,0,0,5,3] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step252019 : Forces 13 101 12 [2,7,6,0,1,0,10,4,11,0,5,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step252020 : Forces 13 101 12 [2,7,6,0,1,0,10,4,0,11,5,3] [] Required := by
  refine priced 10003 [(667,p 0x64c4a0524e44831468a41852082902),(1333,p 0x264a503c63142908),(667,p 0x4a523463142908)] ?_
  decide +kernel

theorem step164803 : Forces 13 101 11 [2,7,6,0,1,0,10,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step252016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252017⟩, True.intro⟩, step252018⟩, True.intro⟩, True.intro⟩, step252019⟩, step252020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164804 : Forces 13 101 11 [2,7,6,0,1,0,0,4,10,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step164805 : Forces 13 101 11 [2,7,6,0,1,0,0,4,0,10,5,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step98732 : Forces 13 101 10 [2,7,6,0,1,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step164800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164801⟩, True.intro⟩, step164802⟩, step164803⟩, True.intro⟩, step164804⟩, step164805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48332 : Forces 13 101 9 [2,7,6,0,1,0,0,4,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step98732
  decide +kernel

theorem step21156 : Forces 13 101 8 [2,7,6,0,1,0,0,4,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step48332
  decide +kernel

theorem step21157 : Forces 13 101 8 [2,0,6,7,1,0,0,4,0,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step21158 : Forces 13 101 8 [2,0,6,0,1,7,0,4,0,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step21159 : Forces 13 101 8 [2,0,6,0,1,0,7,4,0,0,5,3] [] Required := by
  refine priced 10002 [(714,p 0x32c98940a49c890628d1883162882),(715,p 0x32a92940949c890628b14830e1882),(1428,p 0x1084)] ?_
  decide +kernel

theorem step21160 : Forces 13 101 8 [2,0,6,0,1,0,0,4,7,0,5,3] [] Required := by
  refine priced 10000 [(909,p 0x32629231482a990628d1883162882),(227,p 0x1929492688c62891083122082),(228,p 0x44f18c50e1882)] ?_
  decide +kernel

theorem step21161 : Forces 13 101 8 [2,0,6,0,1,0,0,4,0,7,5,3] [] Required := by
  refine priced 10004 [(156,p 0x1931282a990628d1883162882),(782,p 0x1931282a890628d1883162882),(156,p 0x15252822890628b14830e1882),(469,p 0x44f18c50e1882)] ?_
  decide +kernel

theorem step9685 : Forces 13 101 7 [2,0,6,0,1,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step21155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21156⟩, True.intro⟩, step21157⟩, True.intro⟩, step21158⟩, step21159⟩, True.intro⟩, step21160⟩, step21161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9686 : Forces 13 101 7 [2,0,0,6,1,0,0,4,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step9687 : Forces 13 101 7 [2,0,0,0,1,6,0,4,0,0,5,3] [] Required := by
  refine priced 9999 [(625,p 0x65931282a49cc24e51e69a3082),(208,p 0x6592d282641cc20e51a58e1882),(417,p 0x65325282239cc1ce51638e1882),(208,p 0xb52838a1082)] ?_
  decide +kernel

theorem step9688 : Forces 13 101 7 [2,0,0,0,1,0,6,4,0,0,5,3] [] Required := by
  refine priced 9998 [(143,p 0x659312818939324c52289e3882),(571,p 0x659312818939324c5227962882),(1429,p 0xa52838a1082)] ?_
  decide +kernel

theorem step9689 : Forces 13 101 7 [2,0,0,0,1,0,0,4,6,0,5,3] [] Required := by
  refine priced 10000 [(333,p 0x64c52462905d524c51e6962882),(334,p 0x64c52462904d320c51e5962882),(333,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step9690 : Forces 13 101 7 [2,0,0,0,1,0,0,4,0,6,5,3] [] Required := by
  refine priced 9998 [(784,p 0x32625055120c51e6962882),(196,p 0x3262504d120c51a58e1882),(196,p 0x264a5044d18c51638e1882),(589,p 0x1134631438a1082)] ?_
  decide +kernel

theorem step3791 : Forces 13 101 6 [2,0,0,0,1,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step9683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9684⟩, step9685⟩, step9686⟩, True.intro⟩, step9687⟩, step9688⟩, True.intro⟩, step9689⟩, step9690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1268 : Forces 13 101 5 [2,0,0,0,1,0,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step3783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3784⟩, step3785⟩, step3786⟩, True.intro⟩, step3787⟩, step3788⟩, True.intro⟩, step3789⟩, step3790⟩, step3791⟩, True.intro⟩
  decide +kernel

theorem step3792 : Forces 13 101 6 [2,0,0,0,1,0,0,0,4,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d320c51e5962882),(1,p 0x32c98a4934d11cc51a4922082),(1,p 0xc98a51344f18c51638e1882)] ?_
  decide +kernel

theorem step9691 : Forces 13 101 7 [2,5,0,0,1,0,0,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step9692 : Forces 13 101 7 [2,5,6,0,1,0,0,0,4,0,0,3] [] Required := by
  refine priced 10003 [(185,p 0xcb262926554c931478c41862082902),(371,p 0xcb262926554c931468c41852082902),(370,p 0xcb262925533c731468a41852082902),(185,p 0x32c98a4934cf1cc5162906),(741,p 0x19294a2279a318a),(741,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step9693 : Forces 13 101 7 [2,5,0,6,1,0,0,0,4,0,0,3] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9694 : Forces 13 101 7 [2,5,0,0,1,6,0,0,4,0,0,3] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step9695 : Forces 13 101 7 [2,5,0,0,1,0,6,0,4,0,0,3] [] Required := by
  refine priced 10001 [(667,p 0xcb262925ca41c992628f34518828c2),(666,p 0xcb262924c941c78e628b2c318818c2),(1334,p 0x5ad6)] ?_
  decide +kernel

theorem step9696 : Forces 13 101 7 [2,5,0,0,1,0,0,6,4,0,0,3] [] Required := by
  refine priced 10001 [(119,p 0xcb26292314832a92629334618830c2),(60,p 0xcb2629231482a992628f34618830c2),(758,p 0xcb2629231482a990628d2c518828c2),(90,p 0x65729492688c628b24418820c2),(163,p 0xc5ac78c63091c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9697 : Forces 13 101 7 [2,5,0,0,1,0,0,0,4,6,0,3] [] Required := by
  refine priced 10003 [(33,p 0xc98b50c5a4caa990628f34618830c2),(228,p 0xc98b50c5a4baa990628f2c518828c2),(195,p 0xc98b50c5a4aaa88e628d2c518828c2),(98,p 0xc98b50c5a4aa688e628d2c518820c2),(749,p 0xc98b50c5a4aa688e628d24418818c2),(98,p 0xc98b50c5a4aa278e628d24418818c2),(260,p 0xc98b50b5a499e78c628b1c318818c2),(33,p 0x1e318c)] ?_
  decide +kernel

theorem step48333 : Forces 13 101 9 [2,5,0,0,1,0,0,0,4,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step164806 : Forces 13 101 11 [2,5,8,0,1,0,0,0,4,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step164807 : Forces 13 101 11 [2,5,8,10,1,0,0,0,4,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step164808 : Forces 13 101 11 [2,5,8,0,1,10,0,0,4,0,6,3] [] Required := by
  refine priced 10000 [(727,p 0x19314932a92730939478c41862083102),(273,p 0x1931492678e73073942908),(364,p 0x1729492639ce)] ?_
  decide +kernel

theorem step252021 : Forces 13 101 12 [2,5,8,0,1,0,10,0,4,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252022 : Forces 13 101 12 [2,5,8,11,1,0,10,0,4,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step431838 : Forces 13 101 15 [2,5,8,0,1,11,10,0,4,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431839 : Forces 13 101 15 [2,5,8,14,1,11,10,0,4,0,6,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step431840 : Forces 13 101 15 [2,5,8,0,1,11,10,14,4,0,6,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c78c41862082902),(1667,p 0x5294)] ?_
  decide +kernel

theorem step449211 : Forces 13 101 17 [2,5,8,0,1,11,10,0,4,14,6,3] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step449212 : Forces 13 101 17 [2,5,8,16,1,11,10,0,4,14,6,3] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step449213 : Forces 13 101 17 [2,5,8,0,1,11,10,16,4,14,6,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step444406 : Forces 13 101 16 [2,5,8,0,1,11,10,0,4,14,6,3] [] Required := by
  refine splitGap ?_ step449211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431841 : Forces 13 101 15 [2,5,8,0,1,11,10,0,4,14,6,3] [] Required := by
  refine advance 0 3 ?_ step444406
  decide +kernel

theorem step403403 : Forces 13 101 14 [2,5,8,0,1,11,10,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step431838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431840⟩, True.intro⟩, step431841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348295 : Forces 13 101 13 [2,5,8,0,1,11,10,0,4,0,6,3] [] Required := by
  refine advance 1 3 ?_ step403403
  decide +kernel

theorem step252023 : Forces 13 101 12 [2,5,8,0,1,11,10,0,4,0,6,3] [] Required := by
  refine advance 4 6 ?_ step348295
  decide +kernel

theorem step252024 : Forces 13 101 12 [2,5,8,0,1,0,10,11,4,0,6,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step252025 : Forces 13 101 12 [2,5,8,0,1,0,10,0,4,11,6,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step164809 : Forces 13 101 11 [2,5,8,0,1,0,10,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step252021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252022⟩, True.intro⟩, step252023⟩, True.intro⟩, step252024⟩, True.intro⟩, step252025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164810 : Forces 13 101 11 [2,5,8,0,1,0,0,10,4,0,6,3] [] Required := by
  refine priced 10005 [(261,p 0x19314918a4174c931478c41862082902),(87,p 0x19314918a4154c931478c41862082902),(261,p 0x19314918a4154c931478a41852082902),(87,p 0x19314918a4134c831478a41852082902),(261,p 0x19314918a4134c831468a41852082902),(173,p 0x5ca52479a318a)] ?_
  decide +kernel

theorem step164811 : Forces 13 101 11 [2,5,8,0,1,0,0,0,4,10,6,3] [] Required := by
  refine priced 10000 [(294,p 0x6554c931478c41852082902),(294,p 0x5d344831478a41852082902),(294,p 0x5d344831468a41852082902),(589,p 0x4d13c73142908)] ?_
  decide +kernel

theorem step98733 : Forces 13 101 10 [2,5,8,0,1,0,0,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step164806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164807⟩, True.intro⟩, step164808⟩, step164809⟩, step164810⟩, True.intro⟩, step164811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48334 : Forces 13 101 9 [2,5,8,0,1,0,0,0,4,0,6,3] [] Required := by
  refine advance 10 12 ?_ step98733
  decide +kernel

theorem step48335 : Forces 13 101 9 [2,5,0,8,1,0,0,0,4,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step48336 : Forces 13 101 9 [2,5,0,0,1,8,0,0,4,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step164812 : Forces 13 101 11 [2,5,0,0,1,0,8,0,4,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252026 : Forces 13 101 12 [2,5,10,0,1,0,8,0,4,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252027 : Forces 13 101 12 [2,5,10,11,1,0,8,0,4,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step252028 : Forces 13 101 12 [2,5,10,0,1,11,8,0,4,0,6,3] [] Required := by
  refine priced 5001 [(338,p 0xc98a499290712830941478c41862082902),(135,p 0xc98a49325071a2906),(135,p 0x3262924c841c2908)] ?_
  decide +kernel

theorem step252029 : Forces 13 101 12 [2,5,10,0,1,0,8,11,4,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step252030 : Forces 13 101 12 [2,5,10,0,1,0,8,0,4,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step164813 : Forces 13 101 11 [2,5,10,0,1,0,8,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step252026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252027⟩, True.intro⟩, step252028⟩, True.intro⟩, step252029⟩, True.intro⟩, step252030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164814 : Forces 13 101 11 [2,5,0,10,1,0,8,0,4,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0x193149324a0e4c831439882c518828c2),(555,p 0x1931492e4a0e44831439882c518828c2),(278,p 0x294a1a318a),(278,p 0x5294)] ?_
  decide +kernel

theorem step164815 : Forces 13 101 11 [2,5,0,0,1,10,8,0,4,0,6,3] [] Required := by
  refine priced 10002 [(444,p 0x19314932520e250612828f3c618830c2),(223,p 0x19314932520e250612828f34518828c2),(666,p 0x64b524990838b1c318818c2)] ?_
  decide +kernel

theorem step164816 : Forces 13 101 11 [2,5,0,0,1,0,8,10,4,0,6,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step164817 : Forces 13 101 11 [2,5,0,0,1,0,8,0,4,10,6,3] [] Required := by
  refine priced 10004 [(619,p 0x64a41c890628f2c518828c2),(206,p 0x54941c78e628d2c518820c2),(309,p 0x4c841c78e628d1c318818c2),(619,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98734 : Forces 13 101 10 [2,5,0,0,1,0,8,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step164812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164813⟩, step164814⟩, True.intro⟩, step164815⟩, True.intro⟩, step164816⟩, True.intro⟩, step164817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48337 : Forces 13 101 9 [2,5,0,0,1,0,8,0,4,0,6,3] [] Required := by
  refine advance 10 12 ?_ step98734
  decide +kernel

theorem step48338 : Forces 13 101 9 [2,5,0,0,1,0,0,8,4,0,6,3] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step48339 : Forces 13 101 9 [2,5,0,0,1,0,0,0,4,8,6,3] [] Required := by
  refine priced 10003 [(556,p 0xcaa890628d2c518828c2),(555,p 0x9a278e628d1c318818c2),(1667,p 0x44f34631458e18c4)] ?_
  decide +kernel

theorem step21162 : Forces 13 101 8 [2,5,0,0,1,0,0,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step48333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48334⟩, step48335⟩, True.intro⟩, step48336⟩, step48337⟩, step48338⟩, True.intro⟩, step48339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9698 : Forces 13 101 7 [2,5,0,0,1,0,0,0,4,0,6,3] [] Required := by
  refine advance 0 2 ?_ step21162
  decide +kernel

theorem step3793 : Forces 13 101 6 [2,5,0,0,1,0,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step9691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9692⟩, step9693⟩, True.intro⟩, step9694⟩, step9695⟩, step9696⟩, True.intro⟩, step9697⟩, step9698⟩, True.intro⟩
  decide +kernel

theorem step3794 : Forces 13 101 6 [2,0,5,0,1,0,0,0,4,0,0,3] [] Required := by
  refine priced 9999 [(238,p 0x1964c524cae992628f1c831a3082),(286,p 0x1964c524caa992628d1883162882),(95,p 0x1964c524ba6990628d1883162882),(571,p 0x1964c5249a678e628b1483121882),(334,p 0xc94a5113cd18c50e1882),(95,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step3795 : Forces 13 101 6 [2,0,0,5,1,0,0,0,4,0,0,3] [] Required := by
  refine priced 10000 [(889,p 0x1964c524ca699062873105962882),(222,p 0x1964c524aa678e62873105962882),(148,p 0xcae52921ce70a1082)] ?_
  decide +kernel

theorem step3796 : Forces 13 101 6 [2,0,0,0,1,5,0,0,4,0,0,3] [] Required := by
  refine priced 10004 [(33,p 0x1964c524cae51cc28e51e79e3082),(326,p 0x1964c524cae51cc28e51e69a3082),(33,p 0x1964c524caa49cc24e51e69a3082),(229,p 0x1964c524caa49cc24e51a69a2882),(33,p 0x1964c524aa649cc24e51a69a2882),(392,p 0x1964c5249a239cc1ce51a58e1882),(130,p 0x64a52878e730739438e1882)] ?_
  decide +kernel

theorem step3797 : Forces 13 101 6 [2,0,0,0,1,0,5,0,4,0,0,3] [] Required := by
  refine priced 9997 [(294,p 0x1964c524c96839324c51e79e3082),(294,p 0x1964c524c96839324c51e6962882),(588,p 0x1964c524992838f1cc51658e1882),(1177,p 0xb5ac1084)] ?_
  decide +kernel

theorem step3798 : Forces 13 101 6 [2,0,0,0,1,0,0,5,4,0,0,3] [] Required := by
  refine priced 10003 [(526,p 0x1964c524629055324c51e5962882),(527,p 0x1964c52462904d320c51a5962882),(175,p 0x62d634631438e1882)] ?_
  decide +kernel

theorem step3799 : Forces 13 101 6 [2,0,0,0,1,0,0,0,4,5,0,3] [] Required := by
  refine priced 10006 [(53,p 0x19316a18b49965528c51e79e3882),(158,p 0x19316a18b49955528c51e69a3082),(105,p 0x19316a18b49554f1cc51a5962882),(1105,p 0x19316a18b4954cf1cc51a58e1882),(158,p 0x19316a18b4954cf1cc51658e1882),(53,p 0x739c38a1082)] ?_
  decide +kernel

theorem step3800 : Forces 13 101 6 [2,0,0,0,1,0,0,0,4,0,5,3] [] Required := by
  refine priced 125 [(1,p 0xc98a49955324c51e69a3082),(7,p 0xc98a49955324c51e6962882),(1,p 0xc98a4994d324c51e6962882),(6,p 0xc98a49344f1cc51658e1882),(3,p 0x739c38a1082)] ?_
  decide +kernel

theorem step1269 : Forces 13 101 5 [2,0,0,0,1,0,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step3792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3793⟩, step3794⟩, step3795⟩, True.intro⟩, step3796⟩, step3797⟩, step3798⟩, True.intro⟩, step3799⟩, step3800⟩, True.intro⟩
  decide +kernel

theorem step1270 : Forces 13 101 5 [2,0,0,0,1,0,0,0,0,4,0,3] [] Required := by
  refine priced 9999 [(563,p 0x3262d465955120c51e6962882),(188,p 0x3262d465955120c51e5962882),(47,p 0x3262d45d344f1cc51a38e1882),(610,p 0x3262d455344f1cc51638e1882),(47,p 0x3262d455144f1cc51638e1882),(141,p 0x3262d455144d18c51638e1882),(47,p 0x3262d45513cd18c51638e1882),(94,p 0x19316a2279a318a10840a1082),(117,p 0xa1082)] ?_
  decide +kernel

theorem step3801 : Forces 13 101 6 [2,0,0,0,1,0,0,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x196594d320c51e5962882),(1,p 0x196534d11cc51a4922082),(1,p 0x194d344f18c51638e1882)] ?_
  decide +kernel

theorem step3802 : Forces 13 101 6 [2,5,0,0,1,0,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4916 : Forces 13 101 7 [1,0,0,0,2,0,0,5,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step4917 : Forces 13 101 7 [1,6,0,0,2,0,0,5,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step25705 : Forces 13 101 9 [1,0,6,0,2,0,0,5,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step108790 : Forces 13 101 11 [1,8,6,0,2,0,0,5,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step108791 : Forces 13 101 11 [1,8,6,10,2,0,0,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step175443 : Forces 13 101 12 [1,8,6,0,2,10,0,5,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step175444 : Forces 13 101 12 [1,8,6,11,2,10,0,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step353735 : Forces 13 101 14 [1,8,6,0,2,10,11,5,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step353736 : Forces 13 101 14 [1,8,6,13,2,10,11,5,0,0,3,4] [] Required := by
  refine collision 2 5 5 7 21 ?_
  decide +kernel

theorem step353737 : Forces 13 101 14 [1,8,6,0,2,10,11,5,13,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c52068c41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step353738 : Forces 13 101 14 [1,8,6,0,2,10,11,5,0,13,3,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step263501 : Forces 13 101 13 [1,8,6,0,2,10,11,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step353735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353737⟩, step353738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175445 : Forces 13 101 12 [1,8,6,0,2,10,11,5,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263501
  decide +kernel

theorem step175446 : Forces 13 101 12 [1,8,6,0,2,10,0,5,11,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730939468c41852082902)] ?_
  decide +kernel

theorem step175447 : Forces 13 101 12 [1,8,6,0,2,10,0,5,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108792 : Forces 13 101 11 [1,8,6,0,2,10,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step175443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175444⟩, True.intro⟩, True.intro⟩, step175445⟩, True.intro⟩, step175446⟩, step175447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108793 : Forces 13 101 11 [1,8,6,0,2,0,10,5,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step108794 : Forces 13 101 11 [1,8,6,0,2,0,0,5,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108795 : Forces 13 101 11 [1,8,6,0,2,0,0,5,0,10,3,4] [] Required := by
  refine priced 10000 [(3333,p 0x264a5044d18c5162106),(1667,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step56644 : Forces 13 101 10 [1,8,6,0,2,0,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step108790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108791⟩, True.intro⟩, step108792⟩, step108793⟩, True.intro⟩, step108794⟩, step108795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25706 : Forces 13 101 9 [1,8,6,0,2,0,0,5,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step56644
  decide +kernel

theorem step25707 : Forces 13 101 9 [1,0,6,8,2,0,0,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step56645 : Forces 13 101 10 [1,0,6,0,2,8,0,5,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step56646 : Forces 13 101 10 [1,9,6,0,2,8,0,5,0,0,3,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step56647 : Forces 13 101 10 [1,0,6,9,2,8,0,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step56648 : Forces 13 101 10 [1,0,6,0,2,8,9,5,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step56649 : Forces 13 101 10 [1,0,6,0,2,8,0,5,9,0,3,4] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step56650 : Forces 13 101 10 [1,0,6,0,2,8,0,5,0,9,3,4] [] Required := by
  refine priced 50 [(2,p 0xc98941320e610728d1883162882),(2,p 0xc94941120e610728d14830e1882),(4,p 0xb94941120e610728d14830e1882),(5,p 0xa1082)] ?_
  decide +kernel

theorem step25708 : Forces 13 101 9 [1,0,6,0,2,8,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step56645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56646⟩, True.intro⟩, step56647⟩, True.intro⟩, True.intro⟩, step56648⟩, True.intro⟩, step56649⟩, step56650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56651 : Forces 13 101 10 [1,0,6,0,2,0,8,5,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step175448 : Forces 13 101 12 [1,9,6,0,2,0,8,5,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175449 : Forces 13 101 12 [1,9,6,11,2,0,8,5,0,0,3,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175450 : Forces 13 101 12 [1,9,6,0,2,11,8,5,0,0,3,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step175451 : Forces 13 101 12 [1,9,6,0,2,0,8,5,11,0,3,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step263502 : Forces 13 101 13 [1,9,6,0,2,0,8,5,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263503 : Forces 13 101 13 [1,9,6,12,2,0,8,5,0,11,3,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step263504 : Forces 13 101 13 [1,9,6,0,2,12,8,5,0,11,3,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step263505 : Forces 13 101 13 [1,9,6,0,2,0,8,5,12,11,3,4] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step175452 : Forces 13 101 12 [1,9,6,0,2,0,8,5,0,11,3,4] [] Required := by
  refine splitGap ?_ step263502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263503⟩, True.intro⟩, step263504⟩, True.intro⟩, True.intro⟩, step263505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108796 : Forces 13 101 11 [1,9,6,0,2,0,8,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step175448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175449⟩, True.intro⟩, step175450⟩, True.intro⟩, True.intro⟩, step175451⟩, step175452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56652 : Forces 13 101 10 [1,9,6,0,2,0,8,5,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step108796
  decide +kernel

theorem step56653 : Forces 13 101 10 [1,0,6,9,2,0,8,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step56654 : Forces 13 101 10 [1,0,6,0,2,9,8,5,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step56655 : Forces 13 101 10 [1,0,6,0,2,0,8,5,9,0,3,4] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step108797 : Forces 13 101 11 [1,0,6,0,2,0,8,5,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step108798 : Forces 13 101 11 [1,10,6,0,2,0,8,5,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step108799 : Forces 13 101 11 [1,0,6,10,2,0,8,5,0,9,3,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step108800 : Forces 13 101 11 [1,0,6,0,2,10,8,5,0,9,3,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step108801 : Forces 13 101 11 [1,0,6,0,2,0,8,5,10,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step56656 : Forces 13 101 10 [1,0,6,0,2,0,8,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step108797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step108798⟩, True.intro⟩, step108799⟩, True.intro⟩, step108800⟩, True.intro⟩, True.intro⟩, step108801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25709 : Forces 13 101 9 [1,0,6,0,2,0,8,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step56651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56652⟩, True.intro⟩, step56653⟩, True.intro⟩, step56654⟩, True.intro⟩, True.intro⟩, step56655⟩, step56656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25710 : Forces 13 101 9 [1,0,6,0,2,0,0,5,8,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step25711 : Forces 13 101 9 [1,0,6,0,2,0,0,5,0,8,3,4] [] Required := by
  refine priced 40 [(3,p 0x1931282a890628d1883162882),(2,p 0x17252822890628b14830e1882),(2,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step11662 : Forces 13 101 8 [1,0,6,0,2,0,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step25705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25706⟩, True.intro⟩, step25707⟩, True.intro⟩, step25708⟩, step25709⟩, True.intro⟩, step25710⟩, step25711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4918 : Forces 13 101 7 [1,0,6,0,2,0,0,5,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11662
  decide +kernel

theorem step4919 : Forces 13 101 7 [1,0,0,6,2,0,0,5,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step4920 : Forces 13 101 7 [1,0,0,0,2,6,0,5,0,0,3,4] [] Required := by
  refine priced 10001 [(426,p 0x65931282a49cc24e52269a3082),(212,p 0x65931282649cc24e51e6962882),(213,p 0x6592d282641cc20e51a58e1882),(213,p 0x65725282241cc20e51a38e1882),(1064,p 0xa52838a1082),(106,p 0xa1082)] ?_
  decide +kernel

theorem step25712 : Forces 13 101 9 [1,0,0,0,2,0,6,5,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step108802 : Forces 13 101 11 [1,8,0,0,2,0,6,5,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263506 : Forces 13 101 13 [1,8,10,0,2,0,6,5,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step263507 : Forces 13 101 13 [1,8,10,12,2,0,6,5,0,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x32c98940b49c99062883103986)] ?_
  decide +kernel

theorem step263508 : Forces 13 101 13 [1,8,10,0,2,12,6,5,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step263509 : Forces 13 101 13 [1,8,10,0,2,0,6,5,12,0,3,4] [] Required := by
  refine priced 33 [(2,p 0xc98a48c5205a8e4c931488c41852082902),(1,p 0xc98a48c5205a8e4c931468a41852082902)] ?_
  decide +kernel

theorem step263510 : Forces 13 101 13 [1,8,10,0,2,0,6,5,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step175453 : Forces 13 101 12 [1,8,10,0,2,0,6,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step263506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263507⟩, True.intro⟩, step263508⟩, True.intro⟩, True.intro⟩, step263509⟩, step263510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108803 : Forces 13 101 11 [1,8,10,0,2,0,6,5,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step175453
  decide +kernel

theorem step108804 : Forces 13 101 11 [1,8,0,10,2,0,6,5,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step108805 : Forces 13 101 11 [1,8,0,0,2,10,6,5,0,0,3,4] [] Required := by
  refine priced 9999 [(833,p 0xcb26250252712930f2c518828c2),(834,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step108806 : Forces 13 101 11 [1,8,0,0,2,0,6,5,10,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262913c518828c2)] ?_
  decide +kernel

theorem step108807 : Forces 13 101 11 [1,8,0,0,2,0,6,5,0,10,3,4] [] Required := by
  refine priced 9999 [(441,p 0xc98940c49c992629134518828c2),(294,p 0xc98940b49c890629134518828c2),(589,p 0x94a478c628b1c318818c2),(882,p 0x18c6)] ?_
  decide +kernel

theorem step56657 : Forces 13 101 10 [1,8,0,0,2,0,6,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step108802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108803⟩, step108804⟩, True.intro⟩, step108805⟩, True.intro⟩, True.intro⟩, step108806⟩, step108807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25713 : Forces 13 101 9 [1,8,0,0,2,0,6,5,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step56657
  decide +kernel

theorem step25714 : Forces 13 101 9 [1,0,8,0,2,0,6,5,0,0,3,4] [] Required := by
  refine priced 9997 [(636,p 0x32c98940c49c99262911c83162882),(91,p 0x32c96940949c890628f1883162882),(182,p 0x194c94a088e628b14830e1882),(1091,p 0x294a0a1082)] ?_
  decide +kernel

theorem step25715 : Forces 13 101 9 [1,0,0,8,2,0,6,5,0,0,3,4] [] Required := by
  refine priced 50 [(3,p 0x32c98940c49c89062883106962882),(2,p 0x32c94940949c89062883106962882)] ?_
  decide +kernel

theorem step25716 : Forces 13 101 9 [1,0,0,0,2,8,6,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step25717 : Forces 13 101 9 [1,0,0,0,2,0,6,5,8,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c5226962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step25718 : Forces 13 101 9 [1,0,0,0,2,0,6,5,0,8,3,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step11663 : Forces 13 101 8 [1,0,0,0,2,0,6,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step25712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25713⟩, step25714⟩, step25715⟩, True.intro⟩, step25716⟩, True.intro⟩, True.intro⟩, step25717⟩, step25718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4921 : Forces 13 101 7 [1,0,0,0,2,0,6,5,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11663
  decide +kernel

theorem step4922 : Forces 13 101 7 [1,0,0,0,2,0,0,5,6,0,3,4] [] Required := by
  refine priced 20 [(1,p 0x64c52462905d324c51e6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step4923 : Forces 13 101 7 [1,0,0,0,2,0,0,5,0,6,3,4] [] Required := by
  refine priced 10002 [(208,p 0x32625055120c51a6962882),(625,p 0x3262504d120c51a5962882),(209,p 0x325a504d120c51a58e1882),(625,p 0x4a5244d18c51638a1082),(625,p 0x1134631438a1082)] ?_
  decide +kernel

theorem step1810 : Forces 13 101 6 [1,0,0,0,2,0,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step4916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4917⟩, step4918⟩, step4919⟩, True.intro⟩, step4920⟩, step4921⟩, True.intro⟩, step4922⟩, step4923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4924 : Forces 13 101 7 [1,0,0,0,2,0,0,0,5,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step4925 : Forces 13 101 7 [1,6,0,0,2,0,0,0,5,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step25719 : Forces 13 101 9 [1,0,6,0,2,0,0,0,5,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step108808 : Forces 13 101 11 [1,8,6,0,2,0,0,0,5,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step108809 : Forces 13 101 11 [1,8,6,10,2,0,0,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step175454 : Forces 13 101 12 [1,8,6,0,2,10,0,0,5,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step175455 : Forces 13 101 12 [1,8,6,11,2,10,0,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step353739 : Forces 13 101 14 [1,8,6,0,2,10,11,0,5,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353740 : Forces 13 101 14 [1,8,6,13,2,10,11,0,5,0,3,4] [] Required := by
  refine collision 2 5 5 7 21 ?_
  decide +kernel

theorem step444827 : Forces 13 101 17 [1,8,6,0,2,10,11,13,5,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444828 : Forces 13 101 17 [1,8,6,16,2,10,11,13,5,0,3,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step444829 : Forces 13 101 17 [1,8,6,0,2,10,11,13,5,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433076 : Forces 13 101 16 [1,8,6,0,2,10,11,13,5,0,3,4] [] Required := by
  refine splitGap ?_ step444827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406194 : Forces 13 101 15 [1,8,6,0,2,10,11,13,5,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433076
  decide +kernel

theorem step353741 : Forces 13 101 14 [1,8,6,0,2,10,11,13,5,0,3,4] [] Required := by
  refine advance 1 3 ?_ step406194
  decide +kernel

theorem step353742 : Forces 13 101 14 [1,8,6,0,2,10,11,0,5,13,3,4] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step263511 : Forces 13 101 13 [1,8,6,0,2,10,11,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step353739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353741⟩, True.intro⟩, step353742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175456 : Forces 13 101 12 [1,8,6,0,2,10,11,0,5,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263511
  decide +kernel

theorem step175457 : Forces 13 101 12 [1,8,6,0,2,10,0,11,5,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730939468c41852082902)] ?_
  decide +kernel

theorem step175458 : Forces 13 101 12 [1,8,6,0,2,10,0,0,5,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108810 : Forces 13 101 11 [1,8,6,0,2,10,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step175454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175455⟩, True.intro⟩, True.intro⟩, step175456⟩, step175457⟩, True.intro⟩, step175458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175459 : Forces 13 101 12 [1,8,6,0,2,0,10,0,5,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175460 : Forces 13 101 12 [1,8,6,11,2,0,10,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step263512 : Forces 13 101 13 [1,8,6,0,2,11,10,0,5,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263513 : Forces 13 101 13 [1,8,6,12,2,11,10,0,5,0,3,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step263514 : Forces 13 101 13 [1,8,6,0,2,11,10,12,5,0,3,4] [] Required := by
  refine priced 10004 [(870,p 0x19314918a40a51c78c41852082902),(217,p 0x64c5242908)] ?_
  decide +kernel

theorem step263515 : Forces 13 101 13 [1,8,6,0,2,11,10,0,5,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step175461 : Forces 13 101 12 [1,8,6,0,2,11,10,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step263512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263514⟩, True.intro⟩, step263515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175462 : Forces 13 101 12 [1,8,6,0,2,0,10,11,5,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step175463 : Forces 13 101 12 [1,8,6,0,2,0,10,0,5,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108811 : Forces 13 101 11 [1,8,6,0,2,0,10,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step175459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175460⟩, True.intro⟩, step175461⟩, True.intro⟩, step175462⟩, True.intro⟩, step175463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108812 : Forces 13 101 11 [1,8,6,0,2,0,0,10,5,0,3,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step108813 : Forces 13 101 11 [1,8,6,0,2,0,0,0,5,10,3,4] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56658 : Forces 13 101 10 [1,8,6,0,2,0,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step108808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108809⟩, True.intro⟩, step108810⟩, step108811⟩, step108812⟩, True.intro⟩, step108813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25720 : Forces 13 101 9 [1,8,6,0,2,0,0,0,5,0,3,4] [] Required := by
  refine advance 0 2 ?_ step56658
  decide +kernel

theorem step25721 : Forces 13 101 9 [1,0,6,8,2,0,0,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step25722 : Forces 13 101 9 [1,0,6,0,2,8,0,0,5,0,3,4] [] Required := by
  refine priced 9999 [(714,p 0x32629265324e612728f1883162882),(536,p 0x3262924d11ce60e728b14830e1882),(357,p 0x14a5111ce70e1882),(179,p 0x111ce70a1082),(178,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step25723 : Forces 13 101 9 [1,0,6,0,2,0,8,0,5,0,3,4] [] Required := by
  refine priced 33 [(1,p 0x32629264b41c992628f1c831a3082),(1,p 0x32629264a41c992628f1883162882),(2,p 0x3262924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step25724 : Forces 13 101 9 [1,0,6,0,2,0,0,8,5,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step25725 : Forces 13 101 9 [1,0,6,0,2,0,0,0,5,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step11664 : Forces 13 101 8 [1,0,6,0,2,0,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step25719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25720⟩, True.intro⟩, step25721⟩, True.intro⟩, step25722⟩, step25723⟩, step25724⟩, True.intro⟩, step25725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4926 : Forces 13 101 7 [1,0,6,0,2,0,0,0,5,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11664
  decide +kernel

theorem step4927 : Forces 13 101 7 [1,0,0,6,2,0,0,0,5,0,3,4] [] Required := by
  refine priced 9998 [(98,p 0x64c524cae99062873106962882),(22,p 0x64c524cae99062873105962882),(655,p 0x64c524ca699062873105962882),(120,p 0x64c524ca688e62873105962882),(11,p 0x64c524ba688e62873105962882),(87,p 0x64c524ba678e62873105962882),(33,p 0x64c5249a678e62873105922082),(98,p 0x64c5249a278e62873105922082),(22,p 0x64c52489e78c628631048a1082),(612,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step4928 : Forces 13 101 7 [1,0,0,0,2,6,0,0,5,0,3,4] [] Required := by
  refine priced 9999 [(120,p 0x64c524caa49cc24e51e79a3082),(482,p 0x64c524caa49cc24e51e6962882),(603,p 0x64c5249a639cc1ce51a58e1882),(241,p 0x529444739c38a1082),(120,p 0x14a50842038a1082),(241,p 0x38a1082),(663,p 0xa1082)] ?_
  decide +kernel

theorem step4929 : Forces 13 101 7 [1,0,0,0,2,0,6,0,5,0,3,4] [] Required := by
  refine priced 10001 [(417,p 0x64c524c96839324c51e6962882),(208,p 0x64c524b92839324c51e6962882),(625,p 0x64c524992838f1cc51a58e1882),(625,p 0x38a1082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step4930 : Forces 13 101 7 [1,0,0,0,2,0,0,6,5,0,3,4] [] Required := by
  refine priced 20 [(1,p 0x64c52462905d324c51e6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step4931 : Forces 13 101 7 [1,0,0,0,2,0,0,0,5,6,3,4] [] Required := by
  refine priced 18 [(1,p 0x194d320c51e5962882),(1,p 0x134d11cc51a4922082),(1,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step1811 : Forces 13 101 6 [1,0,0,0,2,0,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step4924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4925⟩, step4926⟩, step4927⟩, True.intro⟩, step4928⟩, step4929⟩, step4930⟩, True.intro⟩, step4931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1812 : Forces 13 101 6 [1,0,0,0,2,0,0,0,0,5,3,4] [] Required := by
  refine priced 10003 [(690,p 0x6595d120c51e6962882),(43,p 0x65344f1cc51658e1882),(129,p 0x65344f1cc51638e1882),(259,p 0x5d144f1cc51638e1882),(345,p 0x55144d18c51638e1882),(86,p 0x4d13cd18c51638a1082),(603,p 0x113cd18c51238a1082)] ?_
  decide +kernel

theorem step542 : Forces 13 101 5 [1,0,0,0,2,0,0,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6596594d320c51e5962882),(1,p 0x6596534d11cc51a4922082),(1,p 0x6594d344f18c51638e1882)] ?_
  decide +kernel

theorem step4932 : Forces 13 101 7 [1,4,0,0,2,0,0,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step4933 : Forces 13 101 7 [1,4,6,0,2,0,0,0,0,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x196596554c931478c41852082902),(64,p 0x1965965544831468a41852082902),(834,p 0x1965955344831468a41852082902),(64,p 0x1965955344831458a41852082902),(961,p 0xcaa9a279a318a),(577,p 0xcaa9a239ce),(257,p 0xa52839ce)] ?_
  decide +kernel

theorem step4934 : Forces 13 101 7 [1,4,0,6,2,0,0,0,0,0,0,3] [] Required := by
  refine priced 10005 [(152,p 0x196596554c8314418834618830c2),(151,p 0x1965965544831441882c518828c2),(152,p 0x1965965544831439882c518828c2),(151,p 0x196595d344831439882c518828c2),(455,p 0x1965955344731439882c518828c2),(909,p 0x32aa689e318c),(151,p 0x64a52889e318c)] ?_
  decide +kernel

end Pure13L101

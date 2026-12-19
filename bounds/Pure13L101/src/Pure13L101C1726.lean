import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43427 : Forces 13 101 9 [1,0,0,0,7,6,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step153548 : Forces 13 101 11 [1,8,0,0,7,6,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step235000 : Forces 13 101 12 [1,8,10,0,7,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step235001 : Forces 13 101 12 [1,8,10,11,7,6,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step330561 : Forces 13 101 13 [1,8,10,0,7,6,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330562 : Forces 13 101 13 [1,8,10,12,7,6,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step428724 : Forces 13 101 15 [1,8,10,0,7,6,11,12,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428725 : Forces 13 101 15 [1,8,10,14,7,6,11,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428726 : Forces 13 101 15 [1,8,10,0,7,6,11,12,4,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step395220 : Forces 13 101 14 [1,8,10,0,7,6,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step428724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330563 : Forces 13 101 13 [1,8,10,0,7,6,11,12,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step395220
  decide +kernel

theorem step330564 : Forces 13 101 13 [1,8,10,0,7,6,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235002 : Forces 13 101 12 [1,8,10,0,7,6,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330563⟩, True.intro⟩, step330564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330565 : Forces 13 101 13 [1,8,10,0,7,6,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330566 : Forces 13 101 13 [1,8,10,12,7,6,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step330567 : Forces 13 101 13 [1,8,10,0,7,6,12,11,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step330568 : Forces 13 101 13 [1,8,10,0,7,6,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step235003 : Forces 13 101 12 [1,8,10,0,7,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330566⟩, True.intro⟩, True.intro⟩, step330567⟩, True.intro⟩, True.intro⟩, step330568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235004 : Forces 13 101 12 [1,8,10,0,7,6,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step153549 : Forces 13 101 11 [1,8,10,0,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235001⟩, True.intro⟩, True.intro⟩, step235002⟩, step235003⟩, True.intro⟩, step235004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235005 : Forces 13 101 12 [1,8,0,10,7,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step235006 : Forces 13 101 12 [1,8,11,10,7,6,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(794,p 0x19314932992730839439c8),(317,p 0x19314926990730739439c8),(159,p 0xc98a49344739839ca)] ?_
  decide +kernel

theorem step235007 : Forces 13 101 12 [1,8,0,10,7,6,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step330569 : Forces 13 101 13 [1,8,0,10,7,6,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330570 : Forces 13 101 13 [1,8,12,10,7,6,0,11,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step330571 : Forces 13 101 13 [1,8,0,10,7,6,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step330572 : Forces 13 101 13 [1,8,0,10,7,6,0,11,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step235008 : Forces 13 101 12 [1,8,0,10,7,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330571⟩, True.intro⟩, True.intro⟩, step330572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235009 : Forces 13 101 12 [1,8,0,10,7,6,0,0,4,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x133c739820c6)] ?_
  decide +kernel

theorem step153550 : Forces 13 101 11 [1,8,0,10,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235007⟩, step235008⟩, True.intro⟩, step235009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235010 : Forces 13 101 12 [1,8,0,0,7,6,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step330573 : Forces 13 101 13 [1,8,11,0,7,6,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330574 : Forces 13 101 13 [1,8,11,12,7,6,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step330575 : Forces 13 101 13 [1,8,11,0,7,6,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330576 : Forces 13 101 13 [1,8,11,0,7,6,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step235011 : Forces 13 101 12 [1,8,11,0,7,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330575⟩, True.intro⟩, step330576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330577 : Forces 13 101 13 [1,8,0,11,7,6,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330578 : Forces 13 101 13 [1,8,12,11,7,6,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step330579 : Forces 13 101 13 [1,8,0,11,7,6,10,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330580 : Forces 13 101 13 [1,8,0,11,7,6,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step235012 : Forces 13 101 12 [1,8,0,11,7,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330579⟩, True.intro⟩, step330580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330581 : Forces 13 101 13 [1,8,0,0,7,6,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330582 : Forces 13 101 13 [1,8,12,0,7,6,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step330583 : Forces 13 101 13 [1,8,0,12,7,6,10,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step330584 : Forces 13 101 13 [1,8,0,0,7,6,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step235013 : Forces 13 101 12 [1,8,0,0,7,6,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330582⟩, step330583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235014 : Forces 13 101 12 [1,8,0,0,7,6,10,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153551 : Forces 13 101 11 [1,8,0,0,7,6,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235011⟩, step235012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235013⟩, True.intro⟩, step235014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235015 : Forces 13 101 12 [1,8,0,0,7,6,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step330585 : Forces 13 101 13 [1,8,11,0,7,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330586 : Forces 13 101 13 [1,8,11,12,7,6,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step443095 : Forces 13 101 16 [1,8,11,0,7,6,12,10,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443096 : Forces 13 101 16 [1,8,11,15,7,6,12,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step443097 : Forces 13 101 16 [1,8,11,0,7,6,12,10,4,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step428727 : Forces 13 101 15 [1,8,11,0,7,6,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step443095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395221 : Forces 13 101 14 [1,8,11,0,7,6,12,10,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step428727
  decide +kernel

theorem step330587 : Forces 13 101 13 [1,8,11,0,7,6,12,10,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step395221
  decide +kernel

theorem step330588 : Forces 13 101 13 [1,8,11,0,7,6,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step235016 : Forces 13 101 12 [1,8,11,0,7,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330586⟩, True.intro⟩, True.intro⟩, step330587⟩, True.intro⟩, True.intro⟩, step330588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330589 : Forces 13 101 13 [1,8,0,11,7,6,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step330590 : Forces 13 101 13 [1,8,12,11,7,6,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step330591 : Forces 13 101 13 [1,8,0,11,7,6,12,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step330592 : Forces 13 101 13 [1,8,0,11,7,6,0,10,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step235017 : Forces 13 101 12 [1,8,0,11,7,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330591⟩, True.intro⟩, True.intro⟩, step330592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330593 : Forces 13 101 13 [1,8,0,0,7,6,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330594 : Forces 13 101 13 [1,8,12,0,7,6,11,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step330595 : Forces 13 101 13 [1,8,0,12,7,6,11,10,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step330596 : Forces 13 101 13 [1,8,0,0,7,6,11,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235018 : Forces 13 101 12 [1,8,0,0,7,6,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330594⟩, step330595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235019 : Forces 13 101 12 [1,8,0,0,7,6,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153552 : Forces 13 101 11 [1,8,0,0,7,6,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step235015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235016⟩, step235017⟩, True.intro⟩, True.intro⟩, step235018⟩, True.intro⟩, True.intro⟩, step235019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153553 : Forces 13 101 11 [1,8,0,0,7,6,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step90350 : Forces 13 101 10 [1,8,0,0,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153549⟩, step153550⟩, True.intro⟩, True.intro⟩, step153551⟩, step153552⟩, True.intro⟩, step153553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43428 : Forces 13 101 9 [1,8,0,0,7,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90350
  decide +kernel

theorem step90351 : Forces 13 101 10 [1,0,8,0,7,6,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step235020 : Forces 13 101 12 [1,9,8,0,7,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step235021 : Forces 13 101 12 [1,9,8,11,7,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step235022 : Forces 13 101 12 [1,9,8,0,7,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step330597 : Forces 13 101 13 [1,9,8,0,7,6,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step330598 : Forces 13 101 13 [1,9,8,12,7,6,0,11,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step330599 : Forces 13 101 13 [1,9,8,0,7,6,12,11,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step330600 : Forces 13 101 13 [1,9,8,0,7,6,0,11,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step235023 : Forces 13 101 12 [1,9,8,0,7,6,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330598⟩, True.intro⟩, True.intro⟩, step330599⟩, True.intro⟩, True.intro⟩, step330600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235024 : Forces 13 101 12 [1,9,8,0,7,6,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153554 : Forces 13 101 11 [1,9,8,0,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235021⟩, True.intro⟩, True.intro⟩, step235022⟩, step235023⟩, True.intro⟩, step235024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90352 : Forces 13 101 10 [1,9,8,0,7,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153554
  decide +kernel

theorem step90353 : Forces 13 101 10 [1,0,8,9,7,6,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a4994c939841ca1ce4162882),(666,p 0x64c5249a641cc1ce5122082)] ?_
  decide +kernel

theorem step153555 : Forces 13 101 11 [1,0,8,0,7,6,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330601 : Forces 13 101 13 [1,10,8,0,7,6,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330602 : Forces 13 101 13 [1,10,8,12,7,6,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step428728 : Forces 13 101 15 [1,10,8,0,7,6,9,12,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428729 : Forces 13 101 15 [1,10,8,14,7,6,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step428730 : Forces 13 101 15 [1,10,8,0,7,6,9,12,4,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step395222 : Forces 13 101 14 [1,10,8,0,7,6,9,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step428728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330603 : Forces 13 101 13 [1,10,8,0,7,6,9,12,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step395222
  decide +kernel

theorem step330604 : Forces 13 101 13 [1,10,8,0,7,6,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step235025 : Forces 13 101 12 [1,10,8,0,7,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330603⟩, True.intro⟩, step330604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153556 : Forces 13 101 11 [1,10,8,0,7,6,9,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235025
  decide +kernel

theorem step153557 : Forces 13 101 11 [1,0,8,10,7,6,9,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153558 : Forces 13 101 11 [1,0,8,0,7,6,9,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153559 : Forces 13 101 11 [1,0,8,0,7,6,9,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90354 : Forces 13 101 10 [1,0,8,0,7,6,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153556⟩, True.intro⟩, step153557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153558⟩, True.intro⟩, step153559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90355 : Forces 13 101 10 [1,0,8,0,7,6,0,9,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step90356 : Forces 13 101 10 [1,0,8,0,7,6,0,0,4,9,3,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step43429 : Forces 13 101 9 [1,0,8,0,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90352⟩, True.intro⟩, step90353⟩, True.intro⟩, True.intro⟩, step90354⟩, step90355⟩, True.intro⟩, step90356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90357 : Forces 13 101 10 [1,0,0,8,7,6,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step235026 : Forces 13 101 12 [1,9,0,8,7,6,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step235027 : Forces 13 101 12 [1,9,11,8,7,6,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step330605 : Forces 13 101 13 [1,9,0,8,7,6,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330606 : Forces 13 101 13 [1,9,12,8,7,6,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step330607 : Forces 13 101 13 [1,9,0,8,7,6,11,12,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step330608 : Forces 13 101 13 [1,9,0,8,7,6,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235028 : Forces 13 101 12 [1,9,0,8,7,6,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330607⟩, True.intro⟩, step330608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235029 : Forces 13 101 12 [1,9,0,8,7,6,0,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step235030 : Forces 13 101 12 [1,9,0,8,7,6,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step153560 : Forces 13 101 11 [1,9,0,8,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235028⟩, step235029⟩, True.intro⟩, step235030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90358 : Forces 13 101 10 [1,9,0,8,7,6,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153560
  decide +kernel

theorem step90359 : Forces 13 101 10 [1,0,9,8,7,6,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a4994c939841ca1ce4162882),(666,p 0x64c5249a641cc1ce5122082)] ?_
  decide +kernel

theorem step90360 : Forces 13 101 10 [1,0,0,8,7,6,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step90361 : Forces 13 101 10 [1,0,0,8,7,6,0,9,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step90362 : Forces 13 101 10 [1,0,0,8,7,6,0,0,4,9,3,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step43430 : Forces 13 101 9 [1,0,0,8,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90358⟩, step90359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90360⟩, step90361⟩, True.intro⟩, step90362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90363 : Forces 13 101 10 [1,0,0,0,7,6,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step235031 : Forces 13 101 12 [1,9,0,0,7,6,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235032 : Forces 13 101 12 [1,9,11,0,7,6,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step330609 : Forces 13 101 13 [1,9,0,11,7,6,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330610 : Forces 13 101 13 [1,9,12,11,7,6,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step330611 : Forces 13 101 13 [1,9,0,11,7,6,8,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step330612 : Forces 13 101 13 [1,9,0,11,7,6,8,0,4,12,3,2] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step235033 : Forces 13 101 12 [1,9,0,11,7,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330611⟩, True.intro⟩, step330612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235034 : Forces 13 101 12 [1,9,0,0,7,6,8,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2)] ?_
  decide +kernel

theorem step235035 : Forces 13 101 12 [1,9,0,0,7,6,8,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step153561 : Forces 13 101 11 [1,9,0,0,7,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235032⟩, step235033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235034⟩, True.intro⟩, step235035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90364 : Forces 13 101 10 [1,9,0,0,7,6,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153561
  decide +kernel

theorem step153562 : Forces 13 101 11 [1,0,9,0,7,6,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330613 : Forces 13 101 13 [1,10,9,0,7,6,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330614 : Forces 13 101 13 [1,10,9,12,7,6,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step330615 : Forces 13 101 13 [1,10,9,0,7,6,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step330616 : Forces 13 101 13 [1,10,9,0,7,6,8,0,4,12,3,2] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step235036 : Forces 13 101 12 [1,10,9,0,7,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330615⟩, True.intro⟩, step330616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153563 : Forces 13 101 11 [1,10,9,0,7,6,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235036
  decide +kernel

theorem step153564 : Forces 13 101 11 [1,0,9,10,7,6,8,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153565 : Forces 13 101 11 [1,0,9,0,7,6,8,10,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step153566 : Forces 13 101 11 [1,0,9,0,7,6,8,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step90365 : Forces 13 101 10 [1,0,9,0,7,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153563⟩, True.intro⟩, step153564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153565⟩, True.intro⟩, step153566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153567 : Forces 13 101 11 [1,0,0,9,7,6,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step330617 : Forces 13 101 13 [1,10,0,9,7,6,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330618 : Forces 13 101 13 [1,10,12,9,7,6,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step330619 : Forces 13 101 13 [1,10,0,9,7,6,8,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330620 : Forces 13 101 13 [1,10,0,9,7,6,8,0,4,12,3,2] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step235037 : Forces 13 101 12 [1,10,0,9,7,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330619⟩, True.intro⟩, step330620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153568 : Forces 13 101 11 [1,10,0,9,7,6,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235037
  decide +kernel

theorem step153569 : Forces 13 101 11 [1,0,10,9,7,6,8,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153570 : Forces 13 101 11 [1,0,0,9,7,6,8,10,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step153571 : Forces 13 101 11 [1,0,0,9,7,6,8,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step90366 : Forces 13 101 10 [1,0,0,9,7,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153568⟩, step153569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153570⟩, True.intro⟩, step153571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90367 : Forces 13 101 10 [1,0,0,0,7,6,8,9,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step90368 : Forces 13 101 10 [1,0,0,0,7,6,8,0,4,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step43431 : Forces 13 101 9 [1,0,0,0,7,6,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90364⟩, step90365⟩, step90366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90367⟩, True.intro⟩, step90368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90369 : Forces 13 101 10 [1,0,0,0,7,6,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step235038 : Forces 13 101 12 [1,9,0,0,7,6,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step428731 : Forces 13 101 15 [1,9,11,0,7,6,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428732 : Forces 13 101 15 [1,9,11,14,7,6,0,8,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step428733 : Forces 13 101 15 [1,9,11,0,7,6,14,8,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step428734 : Forces 13 101 15 [1,9,11,0,7,6,0,8,4,14,3,2] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step395223 : Forces 13 101 14 [1,9,11,0,7,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428732⟩, True.intro⟩, True.intro⟩, step428733⟩, True.intro⟩, True.intro⟩, step428734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330621 : Forces 13 101 13 [1,9,11,0,7,6,0,8,4,0,3,2] [] Required := by
  refine advance 4 6 ?_ step395223
  decide +kernel

theorem step235039 : Forces 13 101 12 [1,9,11,0,7,6,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step330621
  decide +kernel

theorem step235040 : Forces 13 101 12 [1,9,0,11,7,6,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step235041 : Forces 13 101 12 [1,9,0,0,7,6,11,8,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2)] ?_
  decide +kernel

theorem step235042 : Forces 13 101 12 [1,9,0,0,7,6,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step153572 : Forces 13 101 11 [1,9,0,0,7,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step235038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235039⟩, step235040⟩, True.intro⟩, True.intro⟩, step235041⟩, True.intro⟩, True.intro⟩, step235042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90370 : Forces 13 101 10 [1,9,0,0,7,6,0,8,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153572
  decide +kernel

theorem step90371 : Forces 13 101 10 [1,0,9,0,7,6,0,8,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step90372 : Forces 13 101 10 [1,0,0,9,7,6,0,8,4,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step90373 : Forces 13 101 10 [1,0,0,0,7,6,9,8,4,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step90374 : Forces 13 101 10 [1,0,0,0,7,6,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43432 : Forces 13 101 9 [1,0,0,0,7,6,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step90369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90370⟩, step90371⟩, step90372⟩, True.intro⟩, True.intro⟩, step90373⟩, True.intro⟩, True.intro⟩, step90374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43433 : Forces 13 101 9 [1,0,0,0,7,6,0,0,4,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step19387 : Forces 13 101 8 [1,0,0,0,7,6,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43428⟩, step43429⟩, step43430⟩, True.intro⟩, True.intro⟩, step43431⟩, step43432⟩, True.intro⟩, step43433⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

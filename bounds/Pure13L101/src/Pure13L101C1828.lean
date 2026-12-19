import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45417 : Forces 13 101 9 [2,1,0,0,6,0,0,7,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step45418 : Forces 13 101 9 [2,1,8,0,6,0,0,7,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156751 : Forces 13 101 11 [2,1,0,8,6,0,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step156752 : Forces 13 101 11 [2,1,10,8,6,0,0,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step238613 : Forces 13 101 12 [2,1,0,8,6,10,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238614 : Forces 13 101 12 [2,1,11,8,6,10,0,7,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step238615 : Forces 13 101 12 [2,1,0,8,6,10,11,7,0,0,5,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step238616 : Forces 13 101 12 [2,1,0,8,6,10,0,7,11,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step238617 : Forces 13 101 12 [2,1,0,8,6,10,0,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156753 : Forces 13 101 11 [2,1,0,8,6,10,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238615⟩, True.intro⟩, step238616⟩, step238617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238618 : Forces 13 101 12 [2,1,0,8,6,0,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step238619 : Forces 13 101 12 [2,1,11,8,6,0,10,7,0,0,5,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step238620 : Forces 13 101 12 [2,1,0,8,6,11,10,7,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step238621 : Forces 13 101 12 [2,1,0,8,6,0,10,7,11,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step333998 : Forces 13 101 13 [2,1,0,8,6,0,10,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333999 : Forces 13 101 13 [2,1,12,8,6,0,10,7,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step396475 : Forces 13 101 14 [2,1,0,8,6,12,10,7,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396476 : Forces 13 101 14 [2,1,13,8,6,12,10,7,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396477 : Forces 13 101 14 [2,1,0,8,6,12,10,7,13,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step334000 : Forces 13 101 13 [2,1,0,8,6,12,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step396475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334001 : Forces 13 101 13 [2,1,0,8,6,0,10,7,12,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step238622 : Forces 13 101 12 [2,1,0,8,6,0,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step333998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333999⟩, True.intro⟩, True.intro⟩, step334000⟩, True.intro⟩, True.intro⟩, step334001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156754 : Forces 13 101 11 [2,1,0,8,6,0,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238619⟩, True.intro⟩, True.intro⟩, step238620⟩, True.intro⟩, True.intro⟩, step238621⟩, step238622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156755 : Forces 13 101 11 [2,1,0,8,6,0,0,7,10,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step238623 : Forces 13 101 12 [2,1,0,8,6,0,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step238624 : Forces 13 101 12 [2,1,11,8,6,0,0,7,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step334002 : Forces 13 101 13 [2,1,0,8,6,11,0,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step334003 : Forces 13 101 13 [2,1,12,8,6,11,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334004 : Forces 13 101 13 [2,1,0,8,6,11,12,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step334005 : Forces 13 101 13 [2,1,0,8,6,11,0,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step238625 : Forces 13 101 12 [2,1,0,8,6,11,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step334002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334004⟩, True.intro⟩, step334005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334006 : Forces 13 101 13 [2,1,0,8,6,0,11,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334007 : Forces 13 101 13 [2,1,12,8,6,0,11,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334008 : Forces 13 101 13 [2,1,0,8,6,12,11,7,0,10,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334009 : Forces 13 101 13 [2,1,0,8,6,0,11,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step238626 : Forces 13 101 12 [2,1,0,8,6,0,11,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step334006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334007⟩, True.intro⟩, True.intro⟩, step334008⟩, True.intro⟩, True.intro⟩, step334009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238627 : Forces 13 101 12 [2,1,0,8,6,0,0,7,11,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x134c831439882c518828c2)] ?_
  decide +kernel

theorem step156756 : Forces 13 101 11 [2,1,0,8,6,0,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step238623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238624⟩, True.intro⟩, True.intro⟩, step238625⟩, step238626⟩, True.intro⟩, step238627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93641 : Forces 13 101 10 [2,1,0,8,6,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step156751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156752⟩, True.intro⟩, True.intro⟩, step156753⟩, step156754⟩, True.intro⟩, step156755⟩, step156756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45419 : Forces 13 101 9 [2,1,0,8,6,0,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93641
  decide +kernel

theorem step156757 : Forces 13 101 11 [2,1,0,0,6,8,0,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156758 : Forces 13 101 11 [2,1,10,0,6,8,0,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step238628 : Forces 13 101 12 [2,1,0,10,6,8,0,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238629 : Forces 13 101 12 [2,1,11,10,6,8,0,7,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step238630 : Forces 13 101 12 [2,1,0,10,6,8,11,7,0,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step238631 : Forces 13 101 12 [2,1,0,10,6,8,0,7,11,0,5,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step238632 : Forces 13 101 12 [2,1,0,10,6,8,0,7,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156759 : Forces 13 101 11 [2,1,0,10,6,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238630⟩, True.intro⟩, step238631⟩, step238632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238633 : Forces 13 101 12 [2,1,0,0,6,8,10,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238634 : Forces 13 101 12 [2,1,11,0,6,8,10,7,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step238635 : Forces 13 101 12 [2,1,0,11,6,8,10,7,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step238636 : Forces 13 101 12 [2,1,0,0,6,8,10,7,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step334010 : Forces 13 101 13 [2,1,0,0,6,8,10,7,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step334011 : Forces 13 101 13 [2,1,12,0,6,8,10,7,0,11,5,4] [] Required := by
  refine priced 8 [(1,p 0x5494a02908),(2,p 0xa4a42908),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step334012 : Forces 13 101 13 [2,1,0,12,6,8,10,7,0,11,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step396478 : Forces 13 101 14 [2,1,0,0,6,8,10,7,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step396479 : Forces 13 101 14 [2,1,13,0,6,8,10,7,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396480 : Forces 13 101 14 [2,1,0,13,6,8,10,7,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334013 : Forces 13 101 13 [2,1,0,0,6,8,10,7,12,11,5,4] [] Required := by
  refine splitGap ?_ step396478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396479⟩, step396480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238637 : Forces 13 101 12 [2,1,0,0,6,8,10,7,0,11,5,4] [] Required := by
  refine splitGap ?_ step334010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334011⟩, step334012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156760 : Forces 13 101 11 [2,1,0,0,6,8,10,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238634⟩, step238635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238636⟩, step238637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238638 : Forces 13 101 12 [2,1,0,0,6,8,0,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step238639 : Forces 13 101 12 [2,1,11,0,6,8,0,7,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step238640 : Forces 13 101 12 [2,1,0,11,6,8,0,7,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step334014 : Forces 13 101 13 [2,1,0,0,6,8,11,7,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334015 : Forces 13 101 13 [2,1,12,0,6,8,11,7,10,0,5,4] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0xb5282108)] ?_
  decide +kernel

theorem step334016 : Forces 13 101 13 [2,1,0,12,6,8,11,7,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334017 : Forces 13 101 13 [2,1,0,0,6,8,11,7,10,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step238641 : Forces 13 101 12 [2,1,0,0,6,8,11,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step334014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334015⟩, step334016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334018 : Forces 13 101 13 [2,1,0,0,6,8,0,7,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334019 : Forces 13 101 13 [2,1,12,0,6,8,0,7,10,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x990730839468a41842082102),(2,p 0x739c2108)] ?_
  decide +kernel

theorem step334020 : Forces 13 101 13 [2,1,0,12,6,8,0,7,10,11,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step334021 : Forces 13 101 13 [2,1,0,0,6,8,12,7,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step238642 : Forces 13 101 12 [2,1,0,0,6,8,0,7,10,11,5,4] [] Required := by
  refine splitGap ?_ step334018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334019⟩, step334020⟩, True.intro⟩, True.intro⟩, step334021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156761 : Forces 13 101 11 [2,1,0,0,6,8,0,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step238638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238639⟩, step238640⟩, True.intro⟩, True.intro⟩, step238641⟩, True.intro⟩, True.intro⟩, step238642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238643 : Forces 13 101 12 [2,1,0,0,6,8,0,7,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step238644 : Forces 13 101 12 [2,1,11,0,6,8,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step334022 : Forces 13 101 13 [2,1,0,11,6,8,0,7,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step334023 : Forces 13 101 13 [2,1,12,11,6,8,0,7,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334024 : Forces 13 101 13 [2,1,0,11,6,8,12,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step334025 : Forces 13 101 13 [2,1,0,11,6,8,0,7,12,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step238645 : Forces 13 101 12 [2,1,0,11,6,8,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step334022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334024⟩, True.intro⟩, step334025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238646 : Forces 13 101 12 [2,1,0,0,6,8,11,7,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step334026 : Forces 13 101 13 [2,1,0,0,6,8,0,7,11,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334027 : Forces 13 101 13 [2,1,12,0,6,8,0,7,11,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334028 : Forces 13 101 13 [2,1,0,12,6,8,0,7,11,10,5,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step334029 : Forces 13 101 13 [2,1,0,0,6,8,12,7,11,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238647 : Forces 13 101 12 [2,1,0,0,6,8,0,7,11,10,5,4] [] Required := by
  refine splitGap ?_ step334026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334027⟩, step334028⟩, True.intro⟩, True.intro⟩, step334029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156762 : Forces 13 101 11 [2,1,0,0,6,8,0,7,0,10,5,4] [] Required := by
  refine splitGap ?_ step238643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238644⟩, step238645⟩, True.intro⟩, True.intro⟩, step238646⟩, True.intro⟩, step238647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93642 : Forces 13 101 10 [2,1,0,0,6,8,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step156757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156758⟩, step156759⟩, True.intro⟩, True.intro⟩, step156760⟩, True.intro⟩, step156761⟩, step156762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45420 : Forces 13 101 9 [2,1,0,0,6,8,0,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93642
  decide +kernel

theorem step156763 : Forces 13 101 11 [2,1,0,0,6,0,8,7,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step156764 : Forces 13 101 11 [2,1,10,0,6,0,8,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step238648 : Forces 13 101 12 [2,1,0,10,6,0,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step238649 : Forces 13 101 12 [2,1,11,10,6,0,8,7,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step334030 : Forces 13 101 13 [2,1,0,10,6,11,8,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334031 : Forces 13 101 13 [2,1,12,10,6,11,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step334032 : Forces 13 101 13 [2,1,0,10,6,11,8,7,12,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step334033 : Forces 13 101 13 [2,1,0,10,6,11,8,7,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step238650 : Forces 13 101 12 [2,1,0,10,6,11,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step334030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334032⟩, step334033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334034 : Forces 13 101 13 [2,1,0,10,6,0,8,7,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334035 : Forces 13 101 13 [2,1,12,10,6,0,8,7,11,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step334036 : Forces 13 101 13 [2,1,0,10,6,12,8,7,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334037 : Forces 13 101 13 [2,1,0,10,6,0,8,7,11,12,5,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step238651 : Forces 13 101 12 [2,1,0,10,6,0,8,7,11,0,5,4] [] Required := by
  refine splitGap ?_ step334034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334035⟩, True.intro⟩, True.intro⟩, step334036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238652 : Forces 13 101 12 [2,1,0,10,6,0,8,7,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156765 : Forces 13 101 11 [2,1,0,10,6,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238649⟩, True.intro⟩, True.intro⟩, step238650⟩, True.intro⟩, True.intro⟩, step238651⟩, step238652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238653 : Forces 13 101 12 [2,1,0,0,6,10,8,7,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238654 : Forces 13 101 12 [2,1,11,0,6,10,8,7,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step334038 : Forces 13 101 13 [2,1,0,11,6,10,8,7,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334039 : Forces 13 101 13 [2,1,12,11,6,10,8,7,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step334040 : Forces 13 101 13 [2,1,0,11,6,10,8,7,12,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334041 : Forces 13 101 13 [2,1,0,11,6,10,8,7,0,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238655 : Forces 13 101 12 [2,1,0,11,6,10,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step334038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334040⟩, step334041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238656 : Forces 13 101 12 [2,1,0,0,6,10,8,7,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step238657 : Forces 13 101 12 [2,1,0,0,6,10,8,7,0,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156766 : Forces 13 101 11 [2,1,0,0,6,10,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step238653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238654⟩, step238655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238656⟩, step238657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238658 : Forces 13 101 12 [2,1,0,0,6,0,8,7,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step238659 : Forces 13 101 12 [2,1,11,0,6,0,8,7,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step238660 : Forces 13 101 12 [2,1,0,11,6,0,8,7,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step238661 : Forces 13 101 12 [2,1,0,0,6,11,8,7,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step238662 : Forces 13 101 12 [2,1,0,0,6,0,8,7,10,11,5,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step156767 : Forces 13 101 11 [2,1,0,0,6,0,8,7,10,0,5,4] [] Required := by
  refine splitGap ?_ step238658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238659⟩, step238660⟩, True.intro⟩, step238661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156768 : Forces 13 101 11 [2,1,0,0,6,0,8,7,0,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93643 : Forces 13 101 10 [2,1,0,0,6,0,8,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step156763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156764⟩, step156765⟩, True.intro⟩, step156766⟩, True.intro⟩, True.intro⟩, step156767⟩, step156768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45421 : Forces 13 101 9 [2,1,0,0,6,0,8,7,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93643
  decide +kernel

theorem step156769 : Forces 13 101 11 [2,1,0,0,6,0,0,7,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step156770 : Forces 13 101 11 [2,1,10,0,6,0,0,7,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step156771 : Forces 13 101 11 [2,1,0,10,6,0,0,7,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step238663 : Forces 13 101 12 [2,1,0,0,6,10,0,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step238664 : Forces 13 101 12 [2,1,11,0,6,10,0,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step238665 : Forces 13 101 12 [2,1,0,11,6,10,0,7,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step334042 : Forces 13 101 13 [2,1,0,0,6,10,11,7,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334043 : Forces 13 101 13 [2,1,12,0,6,10,11,7,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step334044 : Forces 13 101 13 [2,1,0,12,6,10,11,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334045 : Forces 13 101 13 [2,1,0,0,6,10,11,7,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step238666 : Forces 13 101 12 [2,1,0,0,6,10,11,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step334042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334043⟩, step334044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238667 : Forces 13 101 12 [2,1,0,0,6,10,0,7,8,11,5,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step156772 : Forces 13 101 11 [2,1,0,0,6,10,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step238663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238664⟩, step238665⟩, True.intro⟩, True.intro⟩, step238666⟩, True.intro⟩, True.intro⟩, step238667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238668 : Forces 13 101 12 [2,1,0,0,6,0,10,7,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step238669 : Forces 13 101 12 [2,1,11,0,6,0,10,7,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step238670 : Forces 13 101 12 [2,1,0,11,6,0,10,7,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step238671 : Forces 13 101 12 [2,1,0,0,6,11,10,7,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step238672 : Forces 13 101 12 [2,1,0,0,6,0,10,7,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step156773 : Forces 13 101 11 [2,1,0,0,6,0,10,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step238668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238669⟩, step238670⟩, True.intro⟩, step238671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156774 : Forces 13 101 11 [2,1,0,0,6,0,0,7,8,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step93644 : Forces 13 101 10 [2,1,0,0,6,0,0,7,8,0,5,4] [] Required := by
  refine splitGap ?_ step156769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156770⟩, step156771⟩, True.intro⟩, step156772⟩, step156773⟩, True.intro⟩, True.intro⟩, step156774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45422 : Forces 13 101 9 [2,1,0,0,6,0,0,7,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93644
  decide +kernel

theorem step156775 : Forces 13 101 11 [2,1,0,0,6,0,0,7,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step156776 : Forces 13 101 11 [2,1,10,0,6,0,0,7,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step238673 : Forces 13 101 12 [2,1,0,10,6,0,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step238674 : Forces 13 101 12 [2,1,11,10,6,0,0,7,0,8,5,4] [] Required := by
  refine priced 18 [(1,p 0xc9894134c83143988),(1,p 0xc9294134473143188),(1,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step238675 : Forces 13 101 12 [2,1,0,10,6,11,0,7,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step334046 : Forces 13 101 13 [2,1,0,10,6,0,11,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334047 : Forces 13 101 13 [2,1,12,10,6,0,11,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step334048 : Forces 13 101 13 [2,1,0,10,6,12,11,7,0,8,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334049 : Forces 13 101 13 [2,1,0,10,6,0,11,7,12,8,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step238676 : Forces 13 101 12 [2,1,0,10,6,0,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step334046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334047⟩, True.intro⟩, True.intro⟩, step334048⟩, True.intro⟩, True.intro⟩, step334049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238677 : Forces 13 101 12 [2,1,0,10,6,0,0,7,11,8,5,4] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2)] ?_
  decide +kernel

theorem step156777 : Forces 13 101 11 [2,1,0,10,6,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step238673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238674⟩, True.intro⟩, True.intro⟩, step238675⟩, step238676⟩, True.intro⟩, step238677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238678 : Forces 13 101 12 [2,1,0,0,6,10,0,7,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step238679 : Forces 13 101 12 [2,1,11,0,6,10,0,7,0,8,5,4] [] Required := by
  refine priced 10003 [(667,p 0x64c4a0990730739468a41852082902),(2000,p 0x264a504473982908)] ?_
  decide +kernel

theorem step238680 : Forces 13 101 12 [2,1,0,11,6,10,0,7,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step334050 : Forces 13 101 13 [2,1,0,0,6,10,11,7,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step334051 : Forces 13 101 13 [2,1,12,0,6,10,11,7,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step334052 : Forces 13 101 13 [2,1,0,12,6,10,11,7,0,8,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334053 : Forces 13 101 13 [2,1,0,0,6,10,11,7,12,8,5,4] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step238681 : Forces 13 101 12 [2,1,0,0,6,10,11,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step334050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334051⟩, step334052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334054 : Forces 13 101 13 [2,1,0,0,6,10,0,7,11,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334055 : Forces 13 101 13 [2,1,12,0,6,10,0,7,11,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step334056 : Forces 13 101 13 [2,1,0,12,6,10,0,7,11,8,5,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step334057 : Forces 13 101 13 [2,1,0,0,6,10,12,7,11,8,5,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step238682 : Forces 13 101 12 [2,1,0,0,6,10,0,7,11,8,5,4] [] Required := by
  refine splitGap ?_ step334054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334055⟩, step334056⟩, True.intro⟩, True.intro⟩, step334057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156778 : Forces 13 101 11 [2,1,0,0,6,10,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step238678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238679⟩, step238680⟩, True.intro⟩, True.intro⟩, step238681⟩, True.intro⟩, step238682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156779 : Forces 13 101 11 [2,1,0,0,6,0,10,7,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step156780 : Forces 13 101 11 [2,1,0,0,6,0,0,7,10,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93645 : Forces 13 101 10 [2,1,0,0,6,0,0,7,0,8,5,4] [] Required := by
  refine splitGap ?_ step156775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156776⟩, step156777⟩, True.intro⟩, step156778⟩, step156779⟩, True.intro⟩, step156780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45423 : Forces 13 101 9 [2,1,0,0,6,0,0,7,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93645
  decide +kernel

theorem step20045 : Forces 13 101 8 [2,1,0,0,6,0,0,7,0,0,5,4] [] Required := by
  refine splitGap ?_ step45417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45418⟩, step45419⟩, True.intro⟩, step45420⟩, step45421⟩, True.intro⟩, step45422⟩, step45423⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

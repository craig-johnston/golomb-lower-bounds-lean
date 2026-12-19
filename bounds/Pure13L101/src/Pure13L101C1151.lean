import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step76130 : Forces 13 101 10 [1,5,0,0,3,4,0,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step76131 : Forces 13 101 10 [1,5,9,0,3,4,0,0,0,0,8,2] [] Required := by
  refine priced 9999 [(769,p 0x32caa990730839478c41862083102),(3846,p 0x2a9a239ce),(770,p 0xaa64210)] ?_
  decide +kernel

theorem step76132 : Forces 13 101 10 [1,5,0,9,3,4,0,0,0,0,8,2] [] Required := by
  refine priced 10000 [(323,p 0x32cb2990730839441c834618830c2),(107,p 0x32cb2990730839439c834618830c2),(323,p 0x32caa990730839439c834618830c2),(107,p 0x32caa88e730739439c82c518828c2),(3118,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step76133 : Forces 13 101 10 [1,5,0,0,3,4,9,0,0,0,8,2] [] Required := by
  refine priced 10005 [(417,p 0x32cb2520e25061282913c618830c2),(1250,p 0xcaa990838d1c318818c2),(833,p 0x154c842018c6),(417,p 0x4a52)] ?_
  decide +kernel

theorem step212999 : Forces 13 101 12 [1,5,0,0,3,4,0,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step305738 : Forces 13 101 13 [1,5,11,0,3,4,0,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step305739 : Forces 13 101 13 [1,5,11,12,3,4,0,9,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step305740 : Forces 13 101 13 [1,5,11,0,3,4,12,9,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step305741 : Forces 13 101 13 [1,5,11,0,3,4,0,9,12,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a48c520a92730939488e41862083102),(1333,p 0xa52839ce)] ?_
  decide +kernel

theorem step378603 : Forces 13 101 14 [1,5,11,0,3,4,0,9,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378604 : Forces 13 101 14 [1,5,11,13,3,4,0,9,0,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step378605 : Forces 13 101 14 [1,5,11,0,3,4,13,9,0,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step378606 : Forces 13 101 14 [1,5,11,0,3,4,0,9,13,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step305742 : Forces 13 101 13 [1,5,11,0,3,4,0,9,0,12,8,2] [] Required := by
  refine splitGap ?_ step378603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378604⟩, True.intro⟩, True.intro⟩, step378605⟩, True.intro⟩, step378606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213000 : Forces 13 101 12 [1,5,11,0,3,4,0,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step305738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305739⟩, True.intro⟩, True.intro⟩, step305740⟩, True.intro⟩, step305741⟩, step305742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213001 : Forces 13 101 12 [1,5,0,11,3,4,0,9,0,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1964c4a0992730939441c83c618830c2)] ?_
  decide +kernel

theorem step213002 : Forces 13 101 12 [1,5,0,0,3,4,11,9,0,0,8,2] [] Required := by
  refine priced 4999 [(185,p 0x1964c4a0524e29261292913c618830c2),(741,p 0x32a92940d1c318818c2)] ?_
  decide +kernel

theorem step305743 : Forces 13 101 13 [1,5,0,0,3,4,0,9,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step305744 : Forces 13 101 13 [1,5,12,0,3,4,0,9,11,0,8,2] [] Required := by
  refine priced 9997 [(714,p 0xc98a48c520a92730939488c41862083102),(1429,p 0xa52839ce)] ?_
  decide +kernel

theorem step305745 : Forces 13 101 13 [1,5,0,12,3,4,0,9,11,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step305746 : Forces 13 101 13 [1,5,0,0,3,4,12,9,11,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x326292314814a39134618830c2),(2,p 0xc94a48d1c318818c2),(2,p 0xa52818c6)] ?_
  decide +kernel

theorem step305747 : Forces 13 101 13 [1,5,0,0,3,4,0,9,11,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step213003 : Forces 13 101 12 [1,5,0,0,3,4,0,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step305743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305744⟩, step305745⟩, True.intro⟩, True.intro⟩, step305746⟩, True.intro⟩, True.intro⟩, step305747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305748 : Forces 13 101 13 [1,5,0,0,3,4,0,9,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step378607 : Forces 13 101 14 [1,5,12,0,3,4,0,9,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378608 : Forces 13 101 14 [1,5,12,13,3,4,0,9,0,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step378609 : Forces 13 101 14 [1,5,12,0,3,4,13,9,0,11,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step419211 : Forces 13 101 15 [1,5,12,0,3,4,0,9,13,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419212 : Forces 13 101 15 [1,5,12,14,3,4,0,9,13,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step419213 : Forces 13 101 15 [1,5,12,0,3,4,14,9,13,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step378610 : Forces 13 101 14 [1,5,12,0,3,4,0,9,13,11,8,2] [] Required := by
  refine splitGap ?_ step419211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419212⟩, True.intro⟩, True.intro⟩, step419213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305749 : Forces 13 101 13 [1,5,12,0,3,4,0,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step378607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378608⟩, True.intro⟩, True.intro⟩, step378609⟩, True.intro⟩, step378610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305750 : Forces 13 101 13 [1,5,0,12,3,4,0,9,0,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step305751 : Forces 13 101 13 [1,5,0,0,3,4,12,9,0,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step305752 : Forces 13 101 13 [1,5,0,0,3,4,0,9,12,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step213004 : Forces 13 101 12 [1,5,0,0,3,4,0,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step305748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305749⟩, step305750⟩, True.intro⟩, True.intro⟩, step305751⟩, True.intro⟩, step305752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136206 : Forces 13 101 11 [1,5,0,0,3,4,0,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step212999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213000⟩, step213001⟩, True.intro⟩, True.intro⟩, step213002⟩, True.intro⟩, step213003⟩, step213004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76134 : Forces 13 101 10 [1,5,0,0,3,4,0,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136206
  decide +kernel

theorem step213005 : Forces 13 101 12 [1,5,0,0,3,4,0,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step305753 : Forces 13 101 13 [1,5,11,0,3,4,0,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step305754 : Forces 13 101 13 [1,5,11,12,3,4,0,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step305755 : Forces 13 101 13 [1,5,11,0,3,4,12,0,9,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step305756 : Forces 13 101 13 [1,5,11,0,3,4,0,12,9,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520992730939478c41862083102),(2308,p 0xa52839ce)] ?_
  decide +kernel

theorem step378611 : Forces 13 101 14 [1,5,11,0,3,4,0,0,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step378612 : Forces 13 101 14 [1,5,11,13,3,4,0,0,9,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step378613 : Forces 13 101 14 [1,5,11,0,3,4,13,0,9,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step378614 : Forces 13 101 14 [1,5,11,0,3,4,0,13,9,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step305757 : Forces 13 101 13 [1,5,11,0,3,4,0,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step378611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378612⟩, True.intro⟩, True.intro⟩, step378613⟩, step378614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213006 : Forces 13 101 12 [1,5,11,0,3,4,0,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step305753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305754⟩, True.intro⟩, True.intro⟩, step305755⟩, step305756⟩, True.intro⟩, step305757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213007 : Forces 13 101 12 [1,5,0,11,3,4,0,0,9,0,8,2] [] Required := by
  refine priced 9996 [(694,p 0x19314932a92730939441c834618830c2),(139,p 0x1931492a990730839439c834618830c2)] ?_
  decide +kernel

theorem step305758 : Forces 13 101 13 [1,5,0,0,3,4,11,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step305759 : Forces 13 101 13 [1,5,12,0,3,4,11,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step305760 : Forces 13 101 13 [1,5,0,12,3,4,11,0,9,0,8,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step378615 : Forces 13 101 14 [1,5,0,0,3,4,11,12,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step378616 : Forces 13 101 14 [1,5,13,0,3,4,11,12,9,0,8,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step378617 : Forces 13 101 14 [1,5,0,13,3,4,11,12,9,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step378618 : Forces 13 101 14 [1,5,0,0,3,4,11,12,9,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step305761 : Forces 13 101 13 [1,5,0,0,3,4,11,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step378615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378616⟩, step378617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305762 : Forces 13 101 13 [1,5,0,0,3,4,11,0,9,12,8,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step213008 : Forces 13 101 12 [1,5,0,0,3,4,11,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step305758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305759⟩, step305760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305761⟩, True.intro⟩, step305762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305763 : Forces 13 101 13 [1,5,0,0,3,4,0,11,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step305764 : Forces 13 101 13 [1,5,12,0,3,4,0,11,9,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a92730939478c41862083102),(1539,p 0xa52839ce)] ?_
  decide +kernel

theorem step305765 : Forces 13 101 13 [1,5,0,12,3,4,0,11,9,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step378619 : Forces 13 101 14 [1,5,0,0,3,4,12,11,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step378620 : Forces 13 101 14 [1,5,13,0,3,4,12,11,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step378621 : Forces 13 101 14 [1,5,0,13,3,4,12,11,9,0,8,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step378622 : Forces 13 101 14 [1,5,0,0,3,4,12,11,9,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step305766 : Forces 13 101 13 [1,5,0,0,3,4,12,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step378619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378620⟩, step378621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305767 : Forces 13 101 13 [1,5,0,0,3,4,0,11,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step213009 : Forces 13 101 12 [1,5,0,0,3,4,0,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step305763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305764⟩, step305765⟩, True.intro⟩, True.intro⟩, step305766⟩, True.intro⟩, True.intro⟩, step305767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305768 : Forces 13 101 13 [1,5,0,0,3,4,0,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step378623 : Forces 13 101 14 [1,5,12,0,3,4,0,0,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step378624 : Forces 13 101 14 [1,5,12,13,3,4,0,0,9,11,8,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step378625 : Forces 13 101 14 [1,5,12,0,3,4,13,0,9,11,8,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step419214 : Forces 13 101 15 [1,5,12,0,3,4,0,13,9,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419215 : Forces 13 101 15 [1,5,12,14,3,4,0,13,9,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step419216 : Forces 13 101 15 [1,5,12,0,3,4,14,13,9,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step378626 : Forces 13 101 14 [1,5,12,0,3,4,0,13,9,11,8,2] [] Required := by
  refine splitGap ?_ step419214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419215⟩, True.intro⟩, True.intro⟩, step419216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305769 : Forces 13 101 13 [1,5,12,0,3,4,0,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step378623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378624⟩, True.intro⟩, True.intro⟩, step378625⟩, step378626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305770 : Forces 13 101 13 [1,5,0,12,3,4,0,0,9,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step305771 : Forces 13 101 13 [1,5,0,0,3,4,12,0,9,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step305772 : Forces 13 101 13 [1,5,0,0,3,4,0,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step213010 : Forces 13 101 12 [1,5,0,0,3,4,0,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step305768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305769⟩, step305770⟩, True.intro⟩, True.intro⟩, step305771⟩, step305772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136207 : Forces 13 101 11 [1,5,0,0,3,4,0,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step213005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213006⟩, step213007⟩, True.intro⟩, True.intro⟩, step213008⟩, step213009⟩, True.intro⟩, step213010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76135 : Forces 13 101 10 [1,5,0,0,3,4,0,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136207
  decide +kernel

theorem step213011 : Forces 13 101 12 [1,5,0,0,3,4,0,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step213012 : Forces 13 101 12 [1,5,11,0,3,4,0,0,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step213013 : Forces 13 101 12 [1,5,0,11,3,4,0,0,0,9,8,2] [] Required := by
  refine priced 10003 [(667,p 0xcb2992730839441c834618830c2),(666,p 0x5533c739839ca1c318818c2),(1334,p 0x9a239ce)] ?_
  decide +kernel

theorem step213014 : Forces 13 101 12 [1,5,0,0,3,4,11,0,0,9,8,2] [] Required := by
  refine priced 9 [(2,p 0x553210710830d1c318818c2),(1,p 0xa90840d1c318818c2)] ?_
  decide +kernel

theorem step305773 : Forces 13 101 13 [1,5,0,0,3,4,0,11,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step305774 : Forces 13 101 13 [1,5,12,0,3,4,0,11,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step305775 : Forces 13 101 13 [1,5,0,12,3,4,0,11,0,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step305776 : Forces 13 101 13 [1,5,0,0,3,4,12,11,0,9,8,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step378627 : Forces 13 101 14 [1,5,0,0,3,4,0,11,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378628 : Forces 13 101 14 [1,5,13,0,3,4,0,11,12,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step378629 : Forces 13 101 14 [1,5,0,13,3,4,0,11,12,9,8,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step378630 : Forces 13 101 14 [1,5,0,0,3,4,13,11,12,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step305777 : Forces 13 101 13 [1,5,0,0,3,4,0,11,12,9,8,2] [] Required := by
  refine splitGap ?_ step378627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378628⟩, step378629⟩, True.intro⟩, True.intro⟩, step378630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213015 : Forces 13 101 12 [1,5,0,0,3,4,0,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step305773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305774⟩, step305775⟩, True.intro⟩, True.intro⟩, step305776⟩, True.intro⟩, step305777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213016 : Forces 13 101 12 [1,5,0,0,3,4,0,0,11,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step136208 : Forces 13 101 11 [1,5,0,0,3,4,0,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step213011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213012⟩, step213013⟩, True.intro⟩, True.intro⟩, step213014⟩, step213015⟩, step213016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76136 : Forces 13 101 10 [1,5,0,0,3,4,0,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step136208
  decide +kernel

theorem step35873 : Forces 13 101 9 [1,5,0,0,3,4,0,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step76130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76131⟩, step76132⟩, True.intro⟩, True.intro⟩, step76133⟩, step76134⟩, step76135⟩, step76136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7343 : Forces 13 101 7 [1,0,5,0,3,4,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f1483162882),(1,p 0x196594d320e60e728d1083122082),(1,p 0x32ca69a239cc14840e1882)] ?_
  decide +kernel

theorem step7344 : Forces 13 101 7 [1,6,5,0,3,4,0,0,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step7345 : Forces 13 101 7 [1,0,5,6,3,4,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6596594c939841ca1ce4162882),(1,p 0x32cb29a641cc1ce5122082),(1,p 0x196534d11ce60e1882)] ?_
  decide +kernel

theorem step7346 : Forces 13 101 7 [1,0,5,0,3,4,6,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7347 : Forces 13 101 7 [1,0,5,0,3,4,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c98941728e61472911c831a3082),(167,p 0xcb2c98941524e61272911c831a3082),(250,p 0xcb2c98941524e612728d1883162882),(1500,p 0x19294a0a1082),(667,p 0x5ad6)] ?_
  decide +kernel

theorem step7348 : Forces 13 101 7 [1,0,5,0,3,4,0,0,6,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2629265524e612728f18831a3082),(715,p 0x32c94a4933c739839ca10840e1882)] ?_
  decide +kernel

theorem step7349 : Forces 13 101 7 [1,0,5,0,3,4,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(102,p 0xc98b51965528e612728f1c831a3082),(408,p 0xc98b51965524e612728f18831a3082),(510,p 0xc98b51955120e610728d18830e1882),(204,p 0x3262d44d13c739839ca10840e1882),(511,p 0x3262d44d11ce70e1882)] ?_
  decide +kernel

theorem step76137 : Forces 13 101 10 [1,0,5,0,3,4,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step76138 : Forces 13 101 10 [1,9,5,0,3,4,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(769,p 0x32caa990730839478c41862083102),(3846,p 0x2a9a239ce),(770,p 0xaa64210)] ?_
  decide +kernel

theorem step76139 : Forces 13 101 10 [1,0,5,9,3,4,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step76140 : Forces 13 101 10 [1,0,5,0,3,4,9,0,0,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x32cb2520e250612828f1c831a3082),(1429,p 0x5d321080a1082)] ?_
  decide +kernel

theorem step136209 : Forces 13 101 11 [1,0,5,0,3,4,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step305778 : Forces 13 101 13 [1,10,5,0,3,4,0,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step305779 : Forces 13 101 13 [1,10,5,12,3,4,0,9,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step305780 : Forces 13 101 13 [1,10,5,0,3,4,12,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step305781 : Forces 13 101 13 [1,10,5,0,3,4,0,9,12,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0xc98a48c520a92730939478e41862083102),(1429,p 0xa52839ce)] ?_
  decide +kernel

theorem step378631 : Forces 13 101 14 [1,10,5,0,3,4,0,9,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378632 : Forces 13 101 14 [1,10,5,13,3,4,0,9,0,12,6,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step378633 : Forces 13 101 14 [1,10,5,0,3,4,13,9,0,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step419217 : Forces 13 101 15 [1,10,5,0,3,4,0,9,13,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419218 : Forces 13 101 15 [1,10,5,14,3,4,0,9,13,12,6,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step419219 : Forces 13 101 15 [1,10,5,0,3,4,14,9,13,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step378634 : Forces 13 101 14 [1,10,5,0,3,4,0,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step419217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419218⟩, True.intro⟩, True.intro⟩, step419219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305782 : Forces 13 101 13 [1,10,5,0,3,4,0,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step378631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378632⟩, True.intro⟩, True.intro⟩, step378633⟩, True.intro⟩, step378634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213017 : Forces 13 101 12 [1,10,5,0,3,4,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step305778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305779⟩, True.intro⟩, True.intro⟩, step305780⟩, True.intro⟩, step305781⟩, step305782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136210 : Forces 13 101 11 [1,10,5,0,3,4,0,9,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step213017
  decide +kernel

theorem step136211 : Forces 13 101 11 [1,0,5,10,3,4,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step136212 : Forces 13 101 11 [1,0,5,0,3,4,10,9,0,0,6,2] [] Required := by
  refine priced 10000 [(119,p 0x1964c4a0524e25261292911c831a3082),(357,p 0x1964c4a0524e252612928f1c83162882),(1310,p 0x32a92940b10830e1882),(357,p 0x25290a1082)] ?_
  decide +kernel

theorem step136213 : Forces 13 101 11 [1,0,5,0,3,4,0,9,10,0,6,2] [] Required := by
  refine priced 9998 [(588,p 0x19314918a41528e612728f1c831a3082),(294,p 0x19314914a41320e610728d18830e1882),(294,p 0x52941ce70a1082),(1177,p 0x294a0a1082)] ?_
  decide +kernel

theorem step213018 : Forces 13 101 12 [1,0,5,0,3,4,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step213019 : Forces 13 101 12 [1,11,5,0,3,4,0,9,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step213020 : Forces 13 101 12 [1,0,5,11,3,4,0,9,0,10,6,2] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step213021 : Forces 13 101 12 [1,0,5,0,3,4,11,9,0,10,6,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step213022 : Forces 13 101 12 [1,0,5,0,3,4,0,9,11,10,6,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step136214 : Forces 13 101 11 [1,0,5,0,3,4,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step213018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213019⟩, True.intro⟩, step213020⟩, True.intro⟩, True.intro⟩, step213021⟩, True.intro⟩, step213022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76141 : Forces 13 101 10 [1,0,5,0,3,4,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step136209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136210⟩, True.intro⟩, step136211⟩, True.intro⟩, True.intro⟩, step136212⟩, True.intro⟩, step136213⟩, step136214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136215 : Forces 13 101 11 [1,0,5,0,3,4,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step305783 : Forces 13 101 13 [1,10,5,0,3,4,0,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step305784 : Forces 13 101 13 [1,10,5,12,3,4,0,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step305785 : Forces 13 101 13 [1,10,5,0,3,4,12,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step305786 : Forces 13 101 13 [1,10,5,0,3,4,0,12,9,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0xc98a48c520a92730939478e41862083102),(1429,p 0xa52839ce)] ?_
  decide +kernel

theorem step378635 : Forces 13 101 14 [1,10,5,0,3,4,0,0,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step378636 : Forces 13 101 14 [1,10,5,13,3,4,0,0,9,12,6,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step378637 : Forces 13 101 14 [1,10,5,0,3,4,13,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step419220 : Forces 13 101 15 [1,10,5,0,3,4,0,13,9,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419221 : Forces 13 101 15 [1,10,5,14,3,4,0,13,9,12,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step419222 : Forces 13 101 15 [1,10,5,0,3,4,14,13,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step378638 : Forces 13 101 14 [1,10,5,0,3,4,0,13,9,12,6,2] [] Required := by
  refine splitGap ?_ step419220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419221⟩, True.intro⟩, True.intro⟩, step419222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305787 : Forces 13 101 13 [1,10,5,0,3,4,0,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step378635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378636⟩, True.intro⟩, True.intro⟩, step378637⟩, step378638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213023 : Forces 13 101 12 [1,10,5,0,3,4,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step305783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305784⟩, True.intro⟩, True.intro⟩, step305785⟩, step305786⟩, True.intro⟩, step305787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136216 : Forces 13 101 11 [1,10,5,0,3,4,0,0,9,0,6,2] [] Required := by
  refine advance 0 2 ?_ step213023
  decide +kernel

theorem step136217 : Forces 13 101 11 [1,0,5,10,3,4,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step136218 : Forces 13 101 11 [1,0,5,0,3,4,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(441,p 0x19314932520e250612828f1c831a3082),(147,p 0x1931492a4a0e250610828d18830e1882),(368,p 0xc98a493210710830d18830e1882),(147,p 0xc98a493210710830d14830e1882),(1471,p 0x529421080a1082)] ?_
  decide +kernel

theorem step136219 : Forces 13 101 11 [1,0,5,0,3,4,0,10,9,0,6,2] [] Required := by
  refine priced 9998 [(588,p 0x19314918a41528e612728f1c831a3082),(294,p 0x19314914a41320e610728d18830e1882),(294,p 0x52941ce70a1082),(1177,p 0x294a0a1082)] ?_
  decide +kernel

theorem step136220 : Forces 13 101 11 [1,0,5,0,3,4,0,0,9,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step76142 : Forces 13 101 10 [1,0,5,0,3,4,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136216⟩, True.intro⟩, step136217⟩, True.intro⟩, True.intro⟩, step136218⟩, step136219⟩, True.intro⟩, step136220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136221 : Forces 13 101 11 [1,0,5,0,3,4,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step136222 : Forces 13 101 11 [1,10,5,0,3,4,0,0,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step136223 : Forces 13 101 11 [1,0,5,10,3,4,0,0,0,9,6,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step136224 : Forces 13 101 11 [1,0,5,0,3,4,10,0,0,9,6,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step136225 : Forces 13 101 11 [1,0,5,0,3,4,0,10,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0xc94941120e610728d18830e1882)] ?_
  decide +kernel

theorem step136226 : Forces 13 101 11 [1,0,5,0,3,4,0,0,10,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step76143 : Forces 13 101 10 [1,0,5,0,3,4,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step136221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136222⟩, True.intro⟩, step136223⟩, True.intro⟩, True.intro⟩, step136224⟩, step136225⟩, step136226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35874 : Forces 13 101 9 [1,0,5,0,3,4,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step76137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76138⟩, True.intro⟩, step76139⟩, True.intro⟩, True.intro⟩, step76140⟩, step76141⟩, step76142⟩, step76143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16017 : Forces 13 101 8 [1,0,5,0,3,4,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35874
  decide +kernel

theorem step7350 : Forces 13 101 7 [1,0,5,0,3,4,0,0,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step16017
  decide +kernel

theorem step2927 : Forces 13 101 6 [1,0,5,0,3,4,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7344⟩, True.intro⟩, step7345⟩, True.intro⟩, True.intro⟩, step7346⟩, step7347⟩, step7348⟩, step7349⟩, step7350⟩, True.intro⟩
  decide +kernel

theorem step2928 : Forces 13 101 6 [1,0,0,5,3,4,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x1965965324e610728839069a3082),(417,p 0x6594d13c739839ca1ce40a1082),(417,p 0x1965321080a1082)] ?_
  decide +kernel

theorem step2929 : Forces 13 101 6 [1,0,0,0,3,4,5,0,0,0,0,2] [] Required := by
  refine priced 10008 [(455,p 0x1965964c41c5a0c29052279e3882),(606,p 0x6594d321071638e1882),(1060,p 0x65525291238a1082)] ?_
  decide +kernel

theorem step2930 : Forces 13 101 6 [1,0,0,0,3,4,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(170,p 0x1965931283251cc28e52279a3082),(512,p 0x1965931282a51cc24e52269a3082),(57,p 0x1965931282649cc20e51a58e1882),(56,p 0x195494a438a1082),(1307,p 0x64a52838a1082),(114,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7351 : Forces 13 101 7 [1,0,0,0,3,4,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc20e51e5962882),(1,p 0x1964c5249a641cc1ce51a4922082),(1,p 0x3262944d11ce61638e1882)] ?_
  decide +kernel

theorem step7352 : Forces 13 101 7 [1,6,0,0,3,4,0,0,5,0,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step7353 : Forces 13 101 7 [1,0,6,0,3,4,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2629265524e612728f18831a3082),(715,p 0x32c94a4933c739839ca10840e1882)] ?_
  decide +kernel

theorem step7354 : Forces 13 101 7 [1,0,0,6,3,4,0,0,5,0,0,2] [] Required := by
  refine priced 9997 [(21,p 0xcb2629265728e612728939079e3882),(928,p 0xcb2629265324e61072873905962882),(190,p 0xcb262924cf1ce60e72873905922082),(253,p 0xc94a50f1ce60a1082)] ?_
  decide +kernel

theorem step7355 : Forces 13 101 7 [1,0,0,0,3,4,6,0,5,0,0,2] [] Required := by
  refine priced 9999 [(357,p 0xcb2629264c41c620c31052679e3882),(119,p 0xcb2629254941c4a0c25051e79e3882),(357,p 0x32c98a49321071a38e1882),(596,p 0x19294a1238e1882)] ?_
  decide +kernel

theorem step7356 : Forces 13 101 7 [1,0,0,0,3,4,0,6,5,0,0,2] [] Required := by
  refine priced 5000 [(357,p 0xcb2629231482a49cc24e51a69a3082),(143,p 0xcb2629231482a49cc24e51a58e1882)] ?_
  decide +kernel

theorem step7357 : Forces 13 101 7 [1,0,0,0,3,4,0,0,5,6,0,2] [] Required := by
  refine priced 9999 [(63,p 0xc98b50c5a4cb259cc28e51e69a3082),(536,p 0xc98b50c5a4caa49cc24e51e69a3082),(63,p 0xc98b50c5a4caa49cc24e51e6962882),(221,p 0xc98b50c5a49a239cc1ce51a38e1882),(284,p 0xc98b50c5a499e39cc1ce51a38e1882),(221,p 0x19316a2678e730739438e1882),(300,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7358 : Forces 13 101 7 [1,0,0,0,3,4,0,0,5,0,6,2] [] Required := by
  refine priced 9998 [(357,p 0x64c524caa49cc24e51e69a3082),(357,p 0x64c524caa49cc24e51e6962882),(476,p 0x64c5249a239cc1ce51a38e1882),(239,p 0x739c38a1082),(476,p 0x38a1082),(119,p 0xa1082)] ?_
  decide +kernel

theorem step2931 : Forces 13 101 6 [1,0,0,0,3,4,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7352⟩, step7353⟩, step7354⟩, True.intro⟩, True.intro⟩, step7355⟩, step7356⟩, True.intro⟩, step7357⟩, step7358⟩, True.intro⟩
  decide +kernel

theorem step7359 : Forces 13 101 7 [1,0,0,0,3,4,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc20e51e5962882),(1,p 0x19316a329a641cc1ce51a4922082),(1,p 0xc98b5134d11ce61638e1882)] ?_
  decide +kernel

theorem step7360 : Forces 13 101 7 [1,6,0,0,3,4,0,0,0,5,0,2] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step7361 : Forces 13 101 7 [1,0,6,0,3,4,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(238,p 0xc98b51965528e612728f1c831a3082),(159,p 0xc98b51965524e610728f18831a3082),(674,p 0xc98b51955120e610728d18830e1882),(159,p 0x3262d45513c739839ca10840e1882),(397,p 0x19316a2a89e39cc10840e1882),(556,p 0x5ad621080a1082)] ?_
  decide +kernel

theorem step7362 : Forces 13 101 7 [1,0,0,6,3,4,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step7363 : Forces 13 101 7 [1,0,0,0,3,4,6,0,0,5,0,2] [] Required := by
  refine priced 10001 [(345,p 0xc98b51964b41c520c29051e79e3882),(689,p 0x64c5a8ca6420e21061a48e1882),(690,p 0x3262d44d321071638e1882)] ?_
  decide +kernel

theorem step7364 : Forces 13 101 7 [1,0,0,0,3,4,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(303,p 0xc98b51931282a51cc28e52279a3082),(303,p 0xc98b51931282a51cc24e51e69a3082),(303,p 0xc98b51929282241cc20e51a58e1882),(909,p 0x64b5a838a1082),(152,p 0x316b0a1082),(303,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step7365 : Forces 13 101 7 [1,0,0,0,3,4,0,0,6,5,0,2] [] Required := by
  refine priced 9999 [(63,p 0xc98b50c5a4cb259cc28e51e69a3082),(536,p 0xc98b50c5a4caa49cc24e51e69a3082),(63,p 0xc98b50c5a4caa49cc24e51e6962882),(221,p 0xc98b50c5a49a239cc1ce51a38e1882),(284,p 0xc98b50c5a499e39cc1ce51a38e1882),(221,p 0x19316a2678e730739438e1882),(300,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7366 : Forces 13 101 7 [1,0,0,0,3,4,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(139,p 0x32ca641cc20e51e6962882),(1111,p 0x32aa241cc20e51a58e1882),(139,p 0x2a8a239cc1ce51a58e1882),(278,p 0x2a8a239cc1ce51a38e1882),(139,p 0x2a89e39cc1ce51a38e1882),(138,p 0x4d11ce71238a1082),(834,p 0x1321081238a1082),(139,p 0x842038a1082)] ?_
  decide +kernel

theorem step2932 : Forces 13 101 6 [1,0,0,0,3,4,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7360⟩, step7361⟩, step7362⟩, True.intro⟩, True.intro⟩, step7363⟩, step7364⟩, step7365⟩, True.intro⟩, step7366⟩, True.intro⟩
  decide +kernel

theorem step2933 : Forces 13 101 6 [1,0,0,0,3,4,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step2934 : Forces 13 101 6 [1,0,0,0,3,0,4,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839320c51e5962882),(1,p 0x32cb299283911cc51a4922082),(1,p 0x32ca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step16018 : Forces 13 101 8 [1,5,0,0,3,0,4,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101

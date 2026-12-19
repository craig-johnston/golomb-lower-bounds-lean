import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42383 : Forces 13 101 9 [1,0,0,0,4,6,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step228486 : Forces 13 101 12 [1,8,0,0,4,6,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step322030 : Forces 13 101 13 [1,8,11,0,4,6,0,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step322031 : Forces 13 101 13 [1,8,11,12,4,6,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step389752 : Forces 13 101 14 [1,8,11,0,4,6,12,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step425760 : Forces 13 101 15 [1,8,11,13,4,6,12,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step425761 : Forces 13 101 15 [1,8,11,13,4,6,12,14,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step425762 : Forces 13 101 15 [1,8,11,13,4,6,12,0,7,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step389753 : Forces 13 101 14 [1,8,11,13,4,6,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step425760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425761⟩, True.intro⟩, step425762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389754 : Forces 13 101 14 [1,8,11,0,4,6,12,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389755 : Forces 13 101 14 [1,8,11,0,4,6,12,0,7,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step322032 : Forces 13 101 13 [1,8,11,0,4,6,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389754⟩, True.intro⟩, step389755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322033 : Forces 13 101 13 [1,8,11,0,4,6,0,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step322034 : Forces 13 101 13 [1,8,11,0,4,6,0,0,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step228487 : Forces 13 101 12 [1,8,11,0,4,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step322030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322031⟩, True.intro⟩, True.intro⟩, step322032⟩, step322033⟩, True.intro⟩, step322034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322035 : Forces 13 101 13 [1,8,0,11,4,6,0,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step322036 : Forces 13 101 13 [1,8,12,11,4,6,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step389756 : Forces 13 101 14 [1,8,0,11,4,6,12,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389757 : Forces 13 101 14 [1,8,13,11,4,6,12,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step425763 : Forces 13 101 15 [1,8,0,11,4,6,12,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425764 : Forces 13 101 15 [1,8,14,11,4,6,12,13,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step425765 : Forces 13 101 15 [1,8,0,11,4,6,12,13,7,14,3,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step389758 : Forces 13 101 14 [1,8,0,11,4,6,12,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step425763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389759 : Forces 13 101 14 [1,8,0,11,4,6,12,0,7,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step322037 : Forces 13 101 13 [1,8,0,11,4,6,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389758⟩, True.intro⟩, step389759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389760 : Forces 13 101 14 [1,8,0,11,4,6,0,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389761 : Forces 13 101 14 [1,8,13,11,4,6,0,12,7,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step389762 : Forces 13 101 14 [1,8,0,11,4,6,13,12,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step425766 : Forces 13 101 15 [1,8,0,11,4,6,0,12,7,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step425767 : Forces 13 101 15 [1,8,14,11,4,6,0,12,7,13,3,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step425768 : Forces 13 101 15 [1,8,0,11,4,6,14,12,7,13,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step389763 : Forces 13 101 14 [1,8,0,11,4,6,0,12,7,13,3,2] [] Required := by
  refine splitGap ?_ step425766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322038 : Forces 13 101 13 [1,8,0,11,4,6,0,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step389760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389762⟩, True.intro⟩, True.intro⟩, step389763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322039 : Forces 13 101 13 [1,8,0,11,4,6,0,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228488 : Forces 13 101 12 [1,8,0,11,4,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step322035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322037⟩, step322038⟩, True.intro⟩, step322039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322040 : Forces 13 101 13 [1,8,0,0,4,6,11,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step322041 : Forces 13 101 13 [1,8,12,0,4,6,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step389764 : Forces 13 101 14 [1,8,0,12,4,6,11,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389765 : Forces 13 101 14 [1,8,13,12,4,6,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step425769 : Forces 13 101 15 [1,8,0,12,4,6,11,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425770 : Forces 13 101 15 [1,8,14,12,4,6,11,13,7,0,3,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step425771 : Forces 13 101 15 [1,8,0,12,4,6,11,13,7,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step389766 : Forces 13 101 14 [1,8,0,12,4,6,11,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step425769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389767 : Forces 13 101 14 [1,8,0,12,4,6,11,0,7,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step322042 : Forces 13 101 13 [1,8,0,12,4,6,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389766⟩, True.intro⟩, step389767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389768 : Forces 13 101 14 [1,8,0,0,4,6,11,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389769 : Forces 13 101 14 [1,8,13,0,4,6,11,12,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step389770 : Forces 13 101 14 [1,8,0,13,4,6,11,12,7,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step389771 : Forces 13 101 14 [1,8,0,0,4,6,11,12,7,13,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step322043 : Forces 13 101 13 [1,8,0,0,4,6,11,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step389768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389769⟩, step389770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322044 : Forces 13 101 13 [1,8,0,0,4,6,11,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228489 : Forces 13 101 12 [1,8,0,0,4,6,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step322040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322041⟩, step322042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322043⟩, True.intro⟩, step322044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322045 : Forces 13 101 13 [1,8,0,0,4,6,0,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step389772 : Forces 13 101 14 [1,8,12,0,4,6,0,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389773 : Forces 13 101 14 [1,8,12,13,4,6,0,11,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step425772 : Forces 13 101 15 [1,8,12,0,4,6,13,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425773 : Forces 13 101 15 [1,8,12,14,4,6,13,11,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step425774 : Forces 13 101 15 [1,8,12,0,4,6,13,11,7,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389774 : Forces 13 101 14 [1,8,12,0,4,6,13,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step425772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389775 : Forces 13 101 14 [1,8,12,0,4,6,0,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322046 : Forces 13 101 13 [1,8,12,0,4,6,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step389772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389773⟩, True.intro⟩, True.intro⟩, step389774⟩, True.intro⟩, True.intro⟩, step389775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389776 : Forces 13 101 14 [1,8,0,12,4,6,0,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389777 : Forces 13 101 14 [1,8,13,12,4,6,0,11,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step425775 : Forces 13 101 15 [1,8,0,12,4,6,13,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425776 : Forces 13 101 15 [1,8,14,12,4,6,13,11,7,0,3,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step425777 : Forces 13 101 15 [1,8,0,12,4,6,13,11,7,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389778 : Forces 13 101 14 [1,8,0,12,4,6,13,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step425775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389779 : Forces 13 101 14 [1,8,0,12,4,6,0,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322047 : Forces 13 101 13 [1,8,0,12,4,6,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step389776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389778⟩, True.intro⟩, True.intro⟩, step389779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322048 : Forces 13 101 13 [1,8,0,0,4,6,12,11,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step389780 : Forces 13 101 14 [1,8,0,0,4,6,0,11,7,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step389781 : Forces 13 101 14 [1,8,13,0,4,6,0,11,7,12,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step389782 : Forces 13 101 14 [1,8,0,13,4,6,0,11,7,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step389783 : Forces 13 101 14 [1,8,0,0,4,6,13,11,7,12,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step322049 : Forces 13 101 13 [1,8,0,0,4,6,0,11,7,12,3,2] [] Required := by
  refine splitGap ?_ step389780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389781⟩, step389782⟩, True.intro⟩, True.intro⟩, step389783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228490 : Forces 13 101 12 [1,8,0,0,4,6,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step322045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322046⟩, step322047⟩, True.intro⟩, True.intro⟩, step322048⟩, True.intro⟩, True.intro⟩, step322049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228491 : Forces 13 101 12 [1,8,0,0,4,6,0,0,7,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step149768 : Forces 13 101 11 [1,8,0,0,4,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228487⟩, step228488⟩, True.intro⟩, True.intro⟩, step228489⟩, step228490⟩, True.intro⟩, step228491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87716 : Forces 13 101 10 [1,8,0,0,4,6,0,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149768
  decide +kernel

theorem step42384 : Forces 13 101 9 [1,8,0,0,4,6,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87716
  decide +kernel

theorem step87717 : Forces 13 101 10 [1,0,8,0,4,6,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step87718 : Forces 13 101 10 [1,9,8,0,4,6,0,0,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step87719 : Forces 13 101 10 [1,0,8,9,4,6,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step228492 : Forces 13 101 12 [1,0,8,0,4,6,9,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step228493 : Forces 13 101 12 [1,11,8,0,4,6,9,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step228494 : Forces 13 101 12 [1,0,8,11,4,6,9,0,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step228495 : Forces 13 101 12 [1,0,8,0,4,6,9,11,7,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x19314918a40f1883162882),(953,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step228496 : Forces 13 101 12 [1,0,8,0,4,6,9,0,7,11,3,2] [] Required := by
  refine priced 9997 [(208,p 0x32620e310614829320831e3882),(459,p 0x990838f18830e1882),(1416,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step149769 : Forces 13 101 11 [1,0,8,0,4,6,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228493⟩, True.intro⟩, step228494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228495⟩, True.intro⟩, step228496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87720 : Forces 13 101 10 [1,0,8,0,4,6,9,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149769
  decide +kernel

theorem step228497 : Forces 13 101 12 [1,0,8,0,4,6,0,9,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step389784 : Forces 13 101 14 [1,11,8,0,4,6,0,9,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389785 : Forces 13 101 14 [1,11,8,13,4,6,0,9,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step389786 : Forces 13 101 14 [1,11,8,0,4,6,13,9,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step389787 : Forces 13 101 14 [1,11,8,0,4,6,0,9,7,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step322050 : Forces 13 101 13 [1,11,8,0,4,6,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step389784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389785⟩, True.intro⟩, True.intro⟩, step389786⟩, True.intro⟩, True.intro⟩, step389787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228498 : Forces 13 101 12 [1,11,8,0,4,6,0,9,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step322050
  decide +kernel

theorem step228499 : Forces 13 101 12 [1,0,8,11,4,6,0,9,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step228500 : Forces 13 101 12 [1,0,8,0,4,6,11,9,7,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x19314918a40f1883162882),(953,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step228501 : Forces 13 101 12 [1,0,8,0,4,6,0,9,7,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149770 : Forces 13 101 11 [1,0,8,0,4,6,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step228497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228498⟩, True.intro⟩, step228499⟩, True.intro⟩, True.intro⟩, step228500⟩, True.intro⟩, True.intro⟩, step228501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87721 : Forces 13 101 10 [1,0,8,0,4,6,0,9,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149770
  decide +kernel

theorem step87722 : Forces 13 101 10 [1,0,8,0,4,6,0,0,7,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step42385 : Forces 13 101 9 [1,0,8,0,4,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87718⟩, True.intro⟩, step87719⟩, True.intro⟩, True.intro⟩, step87720⟩, step87721⟩, True.intro⟩, step87722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42386 : Forces 13 101 9 [1,0,0,8,4,6,0,0,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32629265324e61072873906962882),(1,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step87723 : Forces 13 101 10 [1,0,0,0,4,6,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step87724 : Forces 13 101 10 [1,9,0,0,4,6,8,0,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step228502 : Forces 13 101 12 [1,0,9,0,4,6,8,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step389788 : Forces 13 101 14 [1,11,9,0,4,6,8,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389789 : Forces 13 101 14 [1,11,9,13,4,6,8,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step389790 : Forces 13 101 14 [1,11,9,0,4,6,8,13,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step389791 : Forces 13 101 14 [1,11,9,0,4,6,8,0,7,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step322051 : Forces 13 101 13 [1,11,9,0,4,6,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389790⟩, True.intro⟩, step389791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228503 : Forces 13 101 12 [1,11,9,0,4,6,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step322051
  decide +kernel

theorem step228504 : Forces 13 101 12 [1,0,9,11,4,6,8,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step228505 : Forces 13 101 12 [1,0,9,0,4,6,8,11,7,0,3,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step228506 : Forces 13 101 12 [1,0,9,0,4,6,8,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step149771 : Forces 13 101 11 [1,0,9,0,4,6,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228503⟩, True.intro⟩, step228504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228505⟩, True.intro⟩, step228506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87725 : Forces 13 101 10 [1,0,9,0,4,6,8,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149771
  decide +kernel

theorem step87726 : Forces 13 101 10 [1,0,0,9,4,6,8,0,7,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step87727 : Forces 13 101 10 [1,0,0,0,4,6,8,9,7,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step87728 : Forces 13 101 10 [1,0,0,0,4,6,8,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42387 : Forces 13 101 9 [1,0,0,0,4,6,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87724⟩, step87725⟩, step87726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87727⟩, True.intro⟩, step87728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87729 : Forces 13 101 10 [1,0,0,0,4,6,0,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step87730 : Forces 13 101 10 [1,9,0,0,4,6,0,8,7,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step87731 : Forces 13 101 10 [1,0,9,0,4,6,0,8,7,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f1883162882),(370,p 0x19314918a41324e610728d1883122082),(185,p 0x19314918a41324e610728d14830e1882),(1296,p 0xa1082)] ?_
  decide +kernel

theorem step87732 : Forces 13 101 10 [1,0,0,9,4,6,0,8,7,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step87733 : Forces 13 101 10 [1,0,0,0,4,6,9,8,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87734 : Forces 13 101 10 [1,0,0,0,4,6,0,8,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step42388 : Forces 13 101 9 [1,0,0,0,4,6,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step87729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87730⟩, step87731⟩, step87732⟩, True.intro⟩, True.intro⟩, step87733⟩, True.intro⟩, True.intro⟩, step87734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42389 : Forces 13 101 9 [1,0,0,0,4,6,0,0,7,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x4cf1ce61638a1082)] ?_
  decide +kernel

theorem step19153 : Forces 13 101 8 [1,0,0,0,4,6,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42384⟩, step42385⟩, step42386⟩, True.intro⟩, True.intro⟩, step42387⟩, step42388⟩, True.intro⟩, step42389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19154 : Forces 13 101 8 [1,0,0,0,4,6,0,0,0,7,3,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step19155 : Forces 13 101 8 [1,0,0,0,4,0,6,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

end Pure13L101

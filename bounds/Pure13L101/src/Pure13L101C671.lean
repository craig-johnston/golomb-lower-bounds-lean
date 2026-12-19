import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65068 : Forces 13 101 10 [1,7,0,0,4,6,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step190597 : Forces 13 101 12 [1,7,9,0,4,6,0,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step190598 : Forces 13 101 12 [1,7,9,11,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step190599 : Forces 13 101 12 [1,7,9,0,4,6,11,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step278435 : Forces 13 101 13 [1,7,9,0,4,6,0,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step278436 : Forces 13 101 13 [1,7,9,12,4,6,0,11,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step362741 : Forces 13 101 14 [1,7,9,0,4,6,12,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step362742 : Forces 13 101 14 [1,7,9,13,4,6,12,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step411003 : Forces 13 101 15 [1,7,9,0,4,6,12,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411004 : Forces 13 101 15 [1,7,9,14,4,6,12,11,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step411005 : Forces 13 101 15 [1,7,9,0,4,6,12,11,13,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step362743 : Forces 13 101 14 [1,7,9,0,4,6,12,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step411003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362744 : Forces 13 101 14 [1,7,9,0,4,6,12,11,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278437 : Forces 13 101 13 [1,7,9,0,4,6,12,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step362741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362743⟩, step362744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362745 : Forces 13 101 14 [1,7,9,0,4,6,0,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362746 : Forces 13 101 14 [1,7,9,13,4,6,0,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362747 : Forces 13 101 14 [1,7,9,0,4,6,13,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step362748 : Forces 13 101 14 [1,7,9,0,4,6,0,11,12,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step278438 : Forces 13 101 13 [1,7,9,0,4,6,0,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step362745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362746⟩, True.intro⟩, True.intro⟩, step362747⟩, True.intro⟩, True.intro⟩, step362748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278439 : Forces 13 101 13 [1,7,9,0,4,6,0,11,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190600 : Forces 13 101 12 [1,7,9,0,4,6,0,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step278435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278436⟩, True.intro⟩, True.intro⟩, step278437⟩, True.intro⟩, step278438⟩, step278439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278440 : Forces 13 101 13 [1,7,9,0,4,6,0,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step278441 : Forces 13 101 13 [1,7,9,12,4,6,0,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step362749 : Forces 13 101 14 [1,7,9,0,4,6,12,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362750 : Forces 13 101 14 [1,7,9,13,4,6,12,0,11,0,2,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step411006 : Forces 13 101 15 [1,7,9,0,4,6,12,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411007 : Forces 13 101 15 [1,7,9,14,4,6,12,13,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step411008 : Forces 13 101 15 [1,7,9,0,4,6,12,13,11,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step362751 : Forces 13 101 14 [1,7,9,0,4,6,12,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step411006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362752 : Forces 13 101 14 [1,7,9,0,4,6,12,0,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278442 : Forces 13 101 13 [1,7,9,0,4,6,12,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step362749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362751⟩, True.intro⟩, step362752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362753 : Forces 13 101 14 [1,7,9,0,4,6,0,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362754 : Forces 13 101 14 [1,7,9,13,4,6,0,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362755 : Forces 13 101 14 [1,7,9,0,4,6,13,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step362756 : Forces 13 101 14 [1,7,9,0,4,6,0,12,11,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step278443 : Forces 13 101 13 [1,7,9,0,4,6,0,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step362753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362754⟩, True.intro⟩, True.intro⟩, step362755⟩, True.intro⟩, True.intro⟩, step362756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278444 : Forces 13 101 13 [1,7,9,0,4,6,0,0,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190601 : Forces 13 101 12 [1,7,9,0,4,6,0,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step278440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278441⟩, True.intro⟩, True.intro⟩, step278442⟩, step278443⟩, True.intro⟩, step278444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190602 : Forces 13 101 12 [1,7,9,0,4,6,0,0,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119789 : Forces 13 101 11 [1,7,9,0,4,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190598⟩, True.intro⟩, True.intro⟩, step190599⟩, step190600⟩, step190601⟩, step190602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65069 : Forces 13 101 10 [1,7,9,0,4,6,0,0,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119789
  decide +kernel

theorem step65070 : Forces 13 101 10 [1,7,0,9,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x32cb2992730839441c83c618830c2),(1333,p 0x5d344739c18c6),(1333,p 0x2a9a239ce),(667,p 0x4a52)] ?_
  decide +kernel

theorem step190603 : Forces 13 101 12 [1,7,0,0,4,6,9,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step190604 : Forces 13 101 12 [1,7,11,0,4,6,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step190605 : Forces 13 101 12 [1,7,0,11,4,6,9,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step278445 : Forces 13 101 13 [1,7,0,0,4,6,9,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step278446 : Forces 13 101 13 [1,7,12,0,4,6,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362757 : Forces 13 101 14 [1,7,0,12,4,6,9,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362758 : Forces 13 101 14 [1,7,13,12,4,6,9,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step411009 : Forces 13 101 15 [1,7,0,12,4,6,9,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411010 : Forces 13 101 15 [1,7,14,12,4,6,9,11,13,0,2,3] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step411011 : Forces 13 101 15 [1,7,0,12,4,6,9,11,13,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step362759 : Forces 13 101 14 [1,7,0,12,4,6,9,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step411009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362760 : Forces 13 101 14 [1,7,0,12,4,6,9,11,0,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step278447 : Forces 13 101 13 [1,7,0,12,4,6,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step362757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362759⟩, step362760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362761 : Forces 13 101 14 [1,7,0,0,4,6,9,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362762 : Forces 13 101 14 [1,7,13,0,4,6,9,11,12,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step362763 : Forces 13 101 14 [1,7,0,13,4,6,9,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362764 : Forces 13 101 14 [1,7,0,0,4,6,9,11,12,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step278448 : Forces 13 101 13 [1,7,0,0,4,6,9,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step362761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362762⟩, step362763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278449 : Forces 13 101 13 [1,7,0,0,4,6,9,11,0,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x992940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step190606 : Forces 13 101 12 [1,7,0,0,4,6,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step278445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278446⟩, step278447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278448⟩, step278449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278450 : Forces 13 101 13 [1,7,0,0,4,6,9,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step278451 : Forces 13 101 13 [1,7,12,0,4,6,9,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step362765 : Forces 13 101 14 [1,7,0,12,4,6,9,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362766 : Forces 13 101 14 [1,7,13,12,4,6,9,0,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step362767 : Forces 13 101 14 [1,7,0,12,4,6,9,13,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step362768 : Forces 13 101 14 [1,7,0,12,4,6,9,0,11,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step278452 : Forces 13 101 13 [1,7,0,12,4,6,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step362765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362767⟩, True.intro⟩, step362768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362769 : Forces 13 101 14 [1,7,0,0,4,6,9,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362770 : Forces 13 101 14 [1,7,13,0,4,6,9,12,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step362771 : Forces 13 101 14 [1,7,0,13,4,6,9,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362772 : Forces 13 101 14 [1,7,0,0,4,6,9,12,11,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step278453 : Forces 13 101 13 [1,7,0,0,4,6,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step362769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362770⟩, step362771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278454 : Forces 13 101 13 [1,7,0,0,4,6,9,0,11,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] ?_
  decide +kernel

theorem step190607 : Forces 13 101 12 [1,7,0,0,4,6,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step278450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278451⟩, step278452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278453⟩, True.intro⟩, step278454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190608 : Forces 13 101 12 [1,7,0,0,4,6,9,0,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x26990838b1c318818c2),(1,p 0x1321081618c6)] ?_
  decide +kernel

theorem step119790 : Forces 13 101 11 [1,7,0,0,4,6,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190604⟩, step190605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190606⟩, step190607⟩, step190608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65071 : Forces 13 101 10 [1,7,0,0,4,6,9,0,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119790
  decide +kernel

theorem step190609 : Forces 13 101 12 [1,7,0,0,4,6,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step278455 : Forces 13 101 13 [1,7,11,0,4,6,0,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step278456 : Forces 13 101 13 [1,7,11,12,4,6,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278457 : Forces 13 101 13 [1,7,11,0,4,6,12,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step362773 : Forces 13 101 14 [1,7,11,0,4,6,0,9,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362774 : Forces 13 101 14 [1,7,11,13,4,6,0,9,12,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step362775 : Forces 13 101 14 [1,7,11,0,4,6,13,9,12,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step362776 : Forces 13 101 14 [1,7,11,0,4,6,0,9,12,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step278458 : Forces 13 101 13 [1,7,11,0,4,6,0,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step362773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362774⟩, True.intro⟩, True.intro⟩, step362775⟩, True.intro⟩, True.intro⟩, step362776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362777 : Forces 13 101 14 [1,7,11,0,4,6,0,9,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step362778 : Forces 13 101 14 [1,7,11,13,4,6,0,9,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step362779 : Forces 13 101 14 [1,7,11,0,4,6,13,9,0,12,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step435341 : Forces 13 101 16 [1,7,11,0,4,6,0,9,13,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step435342 : Forces 13 101 16 [1,7,11,15,4,6,0,9,13,12,2,3] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step435343 : Forces 13 101 16 [1,7,11,0,4,6,15,9,13,12,2,3] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step411012 : Forces 13 101 15 [1,7,11,0,4,6,0,9,13,12,2,3] [] Required := by
  refine splitGap ?_ step435341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435342⟩, True.intro⟩, True.intro⟩, step435343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362780 : Forces 13 101 14 [1,7,11,0,4,6,0,9,13,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411012
  decide +kernel

theorem step278459 : Forces 13 101 13 [1,7,11,0,4,6,0,9,0,12,2,3] [] Required := by
  refine splitGap ?_ step362777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362778⟩, True.intro⟩, True.intro⟩, step362779⟩, True.intro⟩, step362780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190610 : Forces 13 101 12 [1,7,11,0,4,6,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step278455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278456⟩, True.intro⟩, True.intro⟩, step278457⟩, True.intro⟩, step278458⟩, step278459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278460 : Forces 13 101 13 [1,7,0,11,4,6,0,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step278461 : Forces 13 101 13 [1,7,12,11,4,6,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step278462 : Forces 13 101 13 [1,7,0,11,4,6,12,9,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step278463 : Forces 13 101 13 [1,7,0,11,4,6,0,9,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step278464 : Forces 13 101 13 [1,7,0,11,4,6,0,9,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step190611 : Forces 13 101 12 [1,7,0,11,4,6,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step278460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278462⟩, True.intro⟩, step278463⟩, step278464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278465 : Forces 13 101 13 [1,7,0,0,4,6,11,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step278466 : Forces 13 101 13 [1,7,12,0,4,6,11,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362781 : Forces 13 101 14 [1,7,0,12,4,6,11,9,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step362782 : Forces 13 101 14 [1,7,13,12,4,6,11,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step362783 : Forces 13 101 14 [1,7,0,12,4,6,11,9,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step362784 : Forces 13 101 14 [1,7,0,12,4,6,11,9,0,13,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step278467 : Forces 13 101 13 [1,7,0,12,4,6,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step362781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362783⟩, step362784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278468 : Forces 13 101 13 [1,7,0,0,4,6,11,9,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step278469 : Forces 13 101 13 [1,7,0,0,4,6,11,9,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190612 : Forces 13 101 12 [1,7,0,0,4,6,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step278465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278466⟩, step278467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278468⟩, step278469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278470 : Forces 13 101 13 [1,7,0,0,4,6,0,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step278471 : Forces 13 101 13 [1,7,12,0,4,6,0,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362785 : Forces 13 101 14 [1,7,0,12,4,6,0,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362786 : Forces 13 101 14 [1,7,13,12,4,6,0,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step362787 : Forces 13 101 14 [1,7,0,12,4,6,13,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step411013 : Forces 13 101 15 [1,7,0,12,4,6,0,9,11,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step411014 : Forces 13 101 15 [1,7,14,12,4,6,0,9,11,13,2,3] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step411015 : Forces 13 101 15 [1,7,0,12,4,6,14,9,11,13,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step362788 : Forces 13 101 14 [1,7,0,12,4,6,0,9,11,13,2,3] [] Required := by
  refine splitGap ?_ step411013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278472 : Forces 13 101 13 [1,7,0,12,4,6,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step362785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362787⟩, True.intro⟩, True.intro⟩, step362788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362789 : Forces 13 101 14 [1,7,0,0,4,6,12,9,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362790 : Forces 13 101 14 [1,7,13,0,4,6,12,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411016 : Forces 13 101 15 [1,7,0,13,4,6,12,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411017 : Forces 13 101 15 [1,7,14,13,4,6,12,9,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step411018 : Forces 13 101 15 [1,7,0,13,4,6,12,9,11,14,2,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step362791 : Forces 13 101 14 [1,7,0,13,4,6,12,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step411016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362792 : Forces 13 101 14 [1,7,0,0,4,6,12,9,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278473 : Forces 13 101 13 [1,7,0,0,4,6,12,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step362789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362790⟩, step362791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362793 : Forces 13 101 14 [1,7,0,0,4,6,0,9,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step362794 : Forces 13 101 14 [1,7,13,0,4,6,0,9,11,12,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step362795 : Forces 13 101 14 [1,7,0,13,4,6,0,9,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step362796 : Forces 13 101 14 [1,7,0,0,4,6,13,9,11,12,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step278474 : Forces 13 101 13 [1,7,0,0,4,6,0,9,11,12,2,3] [] Required := by
  refine splitGap ?_ step362793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362794⟩, step362795⟩, True.intro⟩, True.intro⟩, step362796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190613 : Forces 13 101 12 [1,7,0,0,4,6,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step278470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278471⟩, step278472⟩, True.intro⟩, True.intro⟩, step278473⟩, True.intro⟩, True.intro⟩, step278474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190614 : Forces 13 101 12 [1,7,0,0,4,6,0,9,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step119791 : Forces 13 101 11 [1,7,0,0,4,6,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190610⟩, step190611⟩, True.intro⟩, True.intro⟩, step190612⟩, True.intro⟩, step190613⟩, step190614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65072 : Forces 13 101 10 [1,7,0,0,4,6,0,9,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119791
  decide +kernel

theorem step190615 : Forces 13 101 12 [1,7,0,0,4,6,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step278475 : Forces 13 101 13 [1,7,11,0,4,6,0,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step278476 : Forces 13 101 13 [1,7,11,12,4,6,0,0,9,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step278477 : Forces 13 101 13 [1,7,11,0,4,6,12,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step362797 : Forces 13 101 14 [1,7,11,0,4,6,0,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362798 : Forces 13 101 14 [1,7,11,13,4,6,0,12,9,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step362799 : Forces 13 101 14 [1,7,11,0,4,6,13,12,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step362800 : Forces 13 101 14 [1,7,11,0,4,6,0,12,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step278478 : Forces 13 101 13 [1,7,11,0,4,6,0,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step362797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362798⟩, True.intro⟩, True.intro⟩, step362799⟩, True.intro⟩, True.intro⟩, step362800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278479 : Forces 13 101 13 [1,7,11,0,4,6,0,0,9,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x9a239cc1ce51a2106)] ?_
  decide +kernel

theorem step190616 : Forces 13 101 12 [1,7,11,0,4,6,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step278475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278476⟩, True.intro⟩, True.intro⟩, step278477⟩, step278478⟩, True.intro⟩, step278479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278480 : Forces 13 101 13 [1,7,0,11,4,6,0,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step278481 : Forces 13 101 13 [1,7,12,11,4,6,0,0,9,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step362801 : Forces 13 101 14 [1,7,0,11,4,6,12,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362802 : Forces 13 101 14 [1,7,13,11,4,6,12,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step362803 : Forces 13 101 14 [1,7,0,11,4,6,12,13,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step362804 : Forces 13 101 14 [1,7,0,11,4,6,12,0,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278482 : Forces 13 101 13 [1,7,0,11,4,6,12,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step362801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362803⟩, True.intro⟩, step362804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278483 : Forces 13 101 13 [1,7,0,11,4,6,0,12,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step278484 : Forces 13 101 13 [1,7,0,11,4,6,0,0,9,12,2,3] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step190617 : Forces 13 101 12 [1,7,0,11,4,6,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step278480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278482⟩, step278483⟩, True.intro⟩, step278484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278485 : Forces 13 101 13 [1,7,0,0,4,6,11,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step362805 : Forces 13 101 14 [1,7,12,0,4,6,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362806 : Forces 13 101 14 [1,7,12,13,4,6,11,0,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step411019 : Forces 13 101 15 [1,7,12,0,4,6,11,13,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411020 : Forces 13 101 15 [1,7,12,14,4,6,11,13,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step411021 : Forces 13 101 15 [1,7,12,0,4,6,11,13,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step362807 : Forces 13 101 14 [1,7,12,0,4,6,11,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step411019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362808 : Forces 13 101 14 [1,7,12,0,4,6,11,0,9,13,2,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] ?_
  decide +kernel

theorem step278486 : Forces 13 101 13 [1,7,12,0,4,6,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step362805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362807⟩, True.intro⟩, step362808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362809 : Forces 13 101 14 [1,7,0,12,4,6,11,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362810 : Forces 13 101 14 [1,7,13,12,4,6,11,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step362811 : Forces 13 101 14 [1,7,0,12,4,6,11,13,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step362812 : Forces 13 101 14 [1,7,0,12,4,6,11,0,9,13,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step278487 : Forces 13 101 13 [1,7,0,12,4,6,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step362809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362811⟩, True.intro⟩, step362812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278488 : Forces 13 101 13 [1,7,0,0,4,6,11,12,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step278489 : Forces 13 101 13 [1,7,0,0,4,6,11,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190618 : Forces 13 101 12 [1,7,0,0,4,6,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step278485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278486⟩, step278487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278488⟩, True.intro⟩, step278489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278490 : Forces 13 101 13 [1,7,0,0,4,6,0,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step278491 : Forces 13 101 13 [1,7,12,0,4,6,0,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362813 : Forces 13 101 14 [1,7,0,12,4,6,0,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step362814 : Forces 13 101 14 [1,7,13,12,4,6,0,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411022 : Forces 13 101 15 [1,7,0,12,4,6,13,11,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411023 : Forces 13 101 15 [1,7,14,12,4,6,13,11,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step411024 : Forces 13 101 15 [1,7,0,12,4,6,13,11,9,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362815 : Forces 13 101 14 [1,7,0,12,4,6,13,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step411022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362816 : Forces 13 101 14 [1,7,0,12,4,6,0,11,9,13,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step278492 : Forces 13 101 13 [1,7,0,12,4,6,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step362813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362815⟩, True.intro⟩, True.intro⟩, step362816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362817 : Forces 13 101 14 [1,7,0,0,4,6,12,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362818 : Forces 13 101 14 [1,7,13,0,4,6,12,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step362819 : Forces 13 101 14 [1,7,0,13,4,6,12,11,9,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step362820 : Forces 13 101 14 [1,7,0,0,4,6,12,11,9,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278493 : Forces 13 101 13 [1,7,0,0,4,6,12,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step362817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362818⟩, step362819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362821 : Forces 13 101 14 [1,7,0,0,4,6,0,11,9,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step362822 : Forces 13 101 14 [1,7,13,0,4,6,0,11,9,12,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step362823 : Forces 13 101 14 [1,7,0,13,4,6,0,11,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step362824 : Forces 13 101 14 [1,7,0,0,4,6,13,11,9,12,2,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step278494 : Forces 13 101 13 [1,7,0,0,4,6,0,11,9,12,2,3] [] Required := by
  refine splitGap ?_ step362821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362822⟩, step362823⟩, True.intro⟩, True.intro⟩, step362824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190619 : Forces 13 101 12 [1,7,0,0,4,6,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step278490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278491⟩, step278492⟩, True.intro⟩, True.intro⟩, step278493⟩, True.intro⟩, True.intro⟩, step278494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190620 : Forces 13 101 12 [1,7,0,0,4,6,0,0,9,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x4d11ce60e728d24318818c2)] ?_
  decide +kernel

theorem step119792 : Forces 13 101 11 [1,7,0,0,4,6,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190616⟩, step190617⟩, True.intro⟩, True.intro⟩, step190618⟩, step190619⟩, True.intro⟩, step190620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65073 : Forces 13 101 10 [1,7,0,0,4,6,0,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119792
  decide +kernel

theorem step65074 : Forces 13 101 10 [1,7,0,0,4,6,0,0,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x4d11ce71618c6),(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step30720 : Forces 13 101 9 [1,7,0,0,4,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65069⟩, step65070⟩, True.intro⟩, True.intro⟩, step65071⟩, step65072⟩, step65073⟩, step65074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14064 : Forces 13 101 8 [1,7,0,0,4,6,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30720
  decide +kernel

end Pure13L101

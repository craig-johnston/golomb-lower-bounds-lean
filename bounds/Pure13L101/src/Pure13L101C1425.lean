import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step144421 : Forces 13 101 11 [1,4,0,9,7,0,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step144422 : Forces 13 101 11 [1,4,10,9,7,0,0,0,3,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step222659 : Forces 13 101 12 [1,4,0,9,7,10,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222660 : Forces 13 101 12 [1,4,11,9,7,10,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step316063 : Forces 13 101 13 [1,4,0,9,7,10,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316064 : Forces 13 101 13 [1,4,12,9,7,10,11,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step316065 : Forces 13 101 13 [1,4,0,9,7,10,11,12,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step316066 : Forces 13 101 13 [1,4,0,9,7,10,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step222661 : Forces 13 101 12 [1,4,0,9,7,10,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316065⟩, True.intro⟩, step316066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316067 : Forces 13 101 13 [1,4,0,9,7,10,0,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step316068 : Forces 13 101 13 [1,4,12,9,7,10,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step316069 : Forces 13 101 13 [1,4,0,9,7,10,12,11,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step316070 : Forces 13 101 13 [1,4,0,9,7,10,0,11,3,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step222662 : Forces 13 101 12 [1,4,0,9,7,10,0,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316069⟩, True.intro⟩, True.intro⟩, step316070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222663 : Forces 13 101 12 [1,4,0,9,7,10,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step144423 : Forces 13 101 11 [1,4,0,9,7,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222661⟩, step222662⟩, True.intro⟩, step222663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222664 : Forces 13 101 12 [1,4,0,9,7,0,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222665 : Forces 13 101 12 [1,4,11,9,7,0,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step316071 : Forces 13 101 13 [1,4,0,9,7,11,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316072 : Forces 13 101 13 [1,4,12,9,7,11,10,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step385812 : Forces 13 101 14 [1,4,0,9,7,11,10,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385813 : Forces 13 101 14 [1,4,13,9,7,11,10,12,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step385814 : Forces 13 101 14 [1,4,0,9,7,11,10,12,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316073 : Forces 13 101 13 [1,4,0,9,7,11,10,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316074 : Forces 13 101 13 [1,4,0,9,7,11,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step222666 : Forces 13 101 12 [1,4,0,9,7,11,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316073⟩, True.intro⟩, step316074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316075 : Forces 13 101 13 [1,4,0,9,7,0,10,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step316076 : Forces 13 101 13 [1,4,12,9,7,0,10,11,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step385815 : Forces 13 101 14 [1,4,0,9,7,12,10,11,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385816 : Forces 13 101 14 [1,4,13,9,7,12,10,11,3,0,6,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step385817 : Forces 13 101 14 [1,4,0,9,7,12,10,11,3,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step316077 : Forces 13 101 13 [1,4,0,9,7,12,10,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step385815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316078 : Forces 13 101 13 [1,4,0,9,7,0,10,11,3,12,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step222667 : Forces 13 101 12 [1,4,0,9,7,0,10,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316076⟩, True.intro⟩, True.intro⟩, step316077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316079 : Forces 13 101 13 [1,4,0,9,7,0,10,0,3,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316080 : Forces 13 101 13 [1,4,12,9,7,0,10,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step316081 : Forces 13 101 13 [1,4,0,9,7,12,10,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step316082 : Forces 13 101 13 [1,4,0,9,7,0,10,12,3,11,6,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step222668 : Forces 13 101 12 [1,4,0,9,7,0,10,0,3,11,6,2] [] Required := by
  refine splitGap ?_ step316079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316080⟩, True.intro⟩, True.intro⟩, step316081⟩, True.intro⟩, step316082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144424 : Forces 13 101 11 [1,4,0,9,7,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222665⟩, True.intro⟩, True.intro⟩, step222666⟩, True.intro⟩, step222667⟩, True.intro⟩, step222668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222669 : Forces 13 101 12 [1,4,0,9,7,0,0,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step222670 : Forces 13 101 12 [1,4,11,9,7,0,0,10,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step316083 : Forces 13 101 13 [1,4,0,9,7,11,0,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step316084 : Forces 13 101 13 [1,4,12,9,7,11,0,10,3,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step423099 : Forces 13 101 15 [1,4,0,9,7,11,12,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423100 : Forces 13 101 15 [1,4,14,9,7,11,12,10,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step423101 : Forces 13 101 15 [1,4,0,9,7,11,12,10,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385818 : Forces 13 101 14 [1,4,0,9,7,11,12,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316085 : Forces 13 101 13 [1,4,0,9,7,11,12,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385818
  decide +kernel

theorem step316086 : Forces 13 101 13 [1,4,0,9,7,11,0,10,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step222671 : Forces 13 101 12 [1,4,0,9,7,11,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316085⟩, True.intro⟩, True.intro⟩, step316086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316087 : Forces 13 101 13 [1,4,0,9,7,0,11,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step316088 : Forces 13 101 13 [1,4,12,9,7,0,11,10,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step423102 : Forces 13 101 15 [1,4,0,9,7,12,11,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423103 : Forces 13 101 15 [1,4,14,9,7,12,11,10,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step423104 : Forces 13 101 15 [1,4,0,9,7,12,11,10,3,14,6,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step385819 : Forces 13 101 14 [1,4,0,9,7,12,11,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316089 : Forces 13 101 13 [1,4,0,9,7,12,11,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385819
  decide +kernel

theorem step316090 : Forces 13 101 13 [1,4,0,9,7,0,11,10,3,12,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step222672 : Forces 13 101 12 [1,4,0,9,7,0,11,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316088⟩, True.intro⟩, True.intro⟩, step316089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222673 : Forces 13 101 12 [1,4,0,9,7,0,0,10,3,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step144425 : Forces 13 101 11 [1,4,0,9,7,0,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222670⟩, True.intro⟩, True.intro⟩, step222671⟩, step222672⟩, True.intro⟩, True.intro⟩, step222673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144426 : Forces 13 101 11 [1,4,0,9,7,0,0,0,3,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step83491 : Forces 13 101 10 [1,4,0,9,7,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144422⟩, True.intro⟩, True.intro⟩, step144423⟩, step144424⟩, step144425⟩, True.intro⟩, step144426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144427 : Forces 13 101 11 [1,4,0,0,7,9,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step222674 : Forces 13 101 12 [1,4,10,0,7,9,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step222675 : Forces 13 101 12 [1,4,10,11,7,9,0,0,3,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step316091 : Forces 13 101 13 [1,4,10,0,7,9,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316092 : Forces 13 101 13 [1,4,10,12,7,9,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step316093 : Forces 13 101 13 [1,4,10,0,7,9,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316094 : Forces 13 101 13 [1,4,10,0,7,9,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222676 : Forces 13 101 12 [1,4,10,0,7,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316093⟩, True.intro⟩, step316094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222677 : Forces 13 101 12 [1,4,10,0,7,9,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222678 : Forces 13 101 12 [1,4,10,0,7,9,0,0,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144428 : Forces 13 101 11 [1,4,10,0,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222675⟩, True.intro⟩, True.intro⟩, step222676⟩, step222677⟩, True.intro⟩, step222678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222679 : Forces 13 101 12 [1,4,0,10,7,9,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222680 : Forces 13 101 12 [1,4,11,10,7,9,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316095 : Forces 13 101 13 [1,4,0,10,7,9,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316096 : Forces 13 101 13 [1,4,12,10,7,9,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step316097 : Forces 13 101 13 [1,4,0,10,7,9,11,12,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step316098 : Forces 13 101 13 [1,4,0,10,7,9,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222681 : Forces 13 101 12 [1,4,0,10,7,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316097⟩, True.intro⟩, step316098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316099 : Forces 13 101 13 [1,4,0,10,7,9,0,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step316100 : Forces 13 101 13 [1,4,12,10,7,9,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step316101 : Forces 13 101 13 [1,4,0,10,7,9,12,11,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step316102 : Forces 13 101 13 [1,4,0,10,7,9,0,11,3,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step222682 : Forces 13 101 12 [1,4,0,10,7,9,0,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316101⟩, True.intro⟩, True.intro⟩, step316102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222683 : Forces 13 101 12 [1,4,0,10,7,9,0,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step144429 : Forces 13 101 11 [1,4,0,10,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222681⟩, step222682⟩, True.intro⟩, step222683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222684 : Forces 13 101 12 [1,4,0,0,7,9,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222685 : Forces 13 101 12 [1,4,11,0,7,9,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316103 : Forces 13 101 13 [1,4,0,11,7,9,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316104 : Forces 13 101 13 [1,4,12,11,7,9,10,0,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step385820 : Forces 13 101 14 [1,4,0,11,7,9,10,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385821 : Forces 13 101 14 [1,4,13,11,7,9,10,12,3,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step385822 : Forces 13 101 14 [1,4,0,11,7,9,10,12,3,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step316105 : Forces 13 101 13 [1,4,0,11,7,9,10,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316106 : Forces 13 101 13 [1,4,0,11,7,9,10,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step222686 : Forces 13 101 12 [1,4,0,11,7,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316105⟩, True.intro⟩, step316106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316107 : Forces 13 101 13 [1,4,0,0,7,9,10,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step316108 : Forces 13 101 13 [1,4,12,0,7,9,10,11,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step316109 : Forces 13 101 13 [1,4,0,12,7,9,10,11,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step316110 : Forces 13 101 13 [1,4,0,0,7,9,10,11,3,12,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step222687 : Forces 13 101 12 [1,4,0,0,7,9,10,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316108⟩, step316109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222688 : Forces 13 101 12 [1,4,0,0,7,9,10,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step144430 : Forces 13 101 11 [1,4,0,0,7,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222685⟩, step222686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222687⟩, True.intro⟩, step222688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222689 : Forces 13 101 12 [1,4,0,0,7,9,0,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step222690 : Forces 13 101 12 [1,4,11,0,7,9,0,10,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316111 : Forces 13 101 13 [1,4,0,11,7,9,0,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step316112 : Forces 13 101 13 [1,4,12,11,7,9,0,10,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step423105 : Forces 13 101 15 [1,4,0,11,7,9,12,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423106 : Forces 13 101 15 [1,4,14,11,7,9,12,10,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step423107 : Forces 13 101 15 [1,4,0,11,7,9,12,10,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385823 : Forces 13 101 14 [1,4,0,11,7,9,12,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316113 : Forces 13 101 13 [1,4,0,11,7,9,12,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385823
  decide +kernel

theorem step316114 : Forces 13 101 13 [1,4,0,11,7,9,0,10,3,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step222691 : Forces 13 101 12 [1,4,0,11,7,9,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316113⟩, True.intro⟩, True.intro⟩, step316114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316115 : Forces 13 101 13 [1,4,0,0,7,9,11,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step316116 : Forces 13 101 13 [1,4,12,0,7,9,11,10,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step423108 : Forces 13 101 15 [1,4,0,12,7,9,11,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423109 : Forces 13 101 15 [1,4,14,12,7,9,11,10,3,0,6,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step423110 : Forces 13 101 15 [1,4,0,12,7,9,11,10,3,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step385824 : Forces 13 101 14 [1,4,0,12,7,9,11,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316117 : Forces 13 101 13 [1,4,0,12,7,9,11,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385824
  decide +kernel

theorem step316118 : Forces 13 101 13 [1,4,0,0,7,9,11,10,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222692 : Forces 13 101 12 [1,4,0,0,7,9,11,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316116⟩, step316117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222693 : Forces 13 101 12 [1,4,0,0,7,9,0,10,3,11,6,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step144431 : Forces 13 101 11 [1,4,0,0,7,9,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222690⟩, step222691⟩, True.intro⟩, True.intro⟩, step222692⟩, True.intro⟩, True.intro⟩, step222693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144432 : Forces 13 101 11 [1,4,0,0,7,9,0,0,3,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step83492 : Forces 13 101 10 [1,4,0,0,7,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144428⟩, step144429⟩, True.intro⟩, True.intro⟩, step144430⟩, step144431⟩, True.intro⟩, step144432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144433 : Forces 13 101 11 [1,4,0,0,7,0,9,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step222694 : Forces 13 101 12 [1,4,10,0,7,0,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step316119 : Forces 13 101 13 [1,4,10,11,7,0,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316120 : Forces 13 101 13 [1,4,10,11,7,12,9,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step316121 : Forces 13 101 13 [1,4,10,11,7,0,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316122 : Forces 13 101 13 [1,4,10,11,7,0,9,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step222695 : Forces 13 101 12 [1,4,10,11,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316120⟩, True.intro⟩, step316121⟩, True.intro⟩, step316122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316123 : Forces 13 101 13 [1,4,10,0,7,11,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316124 : Forces 13 101 13 [1,4,10,12,7,11,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step316125 : Forces 13 101 13 [1,4,10,0,7,11,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316126 : Forces 13 101 13 [1,4,10,0,7,11,9,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222696 : Forces 13 101 12 [1,4,10,0,7,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316125⟩, True.intro⟩, step316126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222697 : Forces 13 101 12 [1,4,10,0,7,0,9,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222698 : Forces 13 101 12 [1,4,10,0,7,0,9,0,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144434 : Forces 13 101 11 [1,4,10,0,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222695⟩, True.intro⟩, step222696⟩, True.intro⟩, step222697⟩, True.intro⟩, step222698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222699 : Forces 13 101 12 [1,4,0,10,7,0,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316127 : Forces 13 101 13 [1,4,11,10,7,0,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316128 : Forces 13 101 13 [1,4,11,10,7,12,9,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step316129 : Forces 13 101 13 [1,4,11,10,7,0,9,12,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step316130 : Forces 13 101 13 [1,4,11,10,7,0,9,0,3,12,6,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step222700 : Forces 13 101 12 [1,4,11,10,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316128⟩, True.intro⟩, step316129⟩, True.intro⟩, step316130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316131 : Forces 13 101 13 [1,4,0,10,7,11,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316132 : Forces 13 101 13 [1,4,12,10,7,11,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step385825 : Forces 13 101 14 [1,4,0,10,7,11,9,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385826 : Forces 13 101 14 [1,4,13,10,7,11,9,12,3,0,6,2] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step385827 : Forces 13 101 14 [1,4,0,10,7,11,9,12,3,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step316133 : Forces 13 101 13 [1,4,0,10,7,11,9,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316134 : Forces 13 101 13 [1,4,0,10,7,11,9,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222701 : Forces 13 101 12 [1,4,0,10,7,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316133⟩, True.intro⟩, step316134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316135 : Forces 13 101 13 [1,4,0,10,7,0,9,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step316136 : Forces 13 101 13 [1,4,12,10,7,0,9,11,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step385828 : Forces 13 101 14 [1,4,0,10,7,12,9,11,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385829 : Forces 13 101 14 [1,4,13,10,7,12,9,11,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385830 : Forces 13 101 14 [1,4,0,10,7,12,9,11,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316137 : Forces 13 101 13 [1,4,0,10,7,12,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step385828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316138 : Forces 13 101 13 [1,4,0,10,7,0,9,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step222702 : Forces 13 101 12 [1,4,0,10,7,0,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316136⟩, True.intro⟩, True.intro⟩, step316137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222703 : Forces 13 101 12 [1,4,0,10,7,0,9,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step144435 : Forces 13 101 11 [1,4,0,10,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222700⟩, True.intro⟩, True.intro⟩, step222701⟩, True.intro⟩, step222702⟩, True.intro⟩, step222703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222704 : Forces 13 101 12 [1,4,0,0,7,10,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step316139 : Forces 13 101 13 [1,4,11,0,7,10,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316140 : Forces 13 101 13 [1,4,11,12,7,10,9,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step316141 : Forces 13 101 13 [1,4,11,0,7,10,9,12,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step316142 : Forces 13 101 13 [1,4,11,0,7,10,9,0,3,12,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step222705 : Forces 13 101 12 [1,4,11,0,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316141⟩, True.intro⟩, step316142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316143 : Forces 13 101 13 [1,4,0,11,7,10,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316144 : Forces 13 101 13 [1,4,12,11,7,10,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step385831 : Forces 13 101 14 [1,4,0,11,7,10,9,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385832 : Forces 13 101 14 [1,4,13,11,7,10,9,12,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step385833 : Forces 13 101 14 [1,4,0,11,7,10,9,12,3,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step316145 : Forces 13 101 13 [1,4,0,11,7,10,9,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316146 : Forces 13 101 13 [1,4,0,11,7,10,9,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step222706 : Forces 13 101 12 [1,4,0,11,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316145⟩, True.intro⟩, step316146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316147 : Forces 13 101 13 [1,4,0,0,7,10,9,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step316148 : Forces 13 101 13 [1,4,12,0,7,10,9,11,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step316149 : Forces 13 101 13 [1,4,0,12,7,10,9,11,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step316150 : Forces 13 101 13 [1,4,0,0,7,10,9,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step222707 : Forces 13 101 12 [1,4,0,0,7,10,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316148⟩, step316149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222708 : Forces 13 101 12 [1,4,0,0,7,10,9,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step144436 : Forces 13 101 11 [1,4,0,0,7,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222705⟩, step222706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222707⟩, True.intro⟩, step222708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222709 : Forces 13 101 12 [1,4,0,0,7,0,9,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step316151 : Forces 13 101 13 [1,4,11,0,7,0,9,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step316152 : Forces 13 101 13 [1,4,11,12,7,0,9,10,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step316153 : Forces 13 101 13 [1,4,11,0,7,12,9,10,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step316154 : Forces 13 101 13 [1,4,11,0,7,0,9,10,3,12,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step222710 : Forces 13 101 12 [1,4,11,0,7,0,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316152⟩, True.intro⟩, step316153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316155 : Forces 13 101 13 [1,4,0,11,7,0,9,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step423111 : Forces 13 101 15 [1,4,12,11,7,0,9,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step423112 : Forces 13 101 15 [1,4,12,11,7,14,9,10,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step423113 : Forces 13 101 15 [1,4,12,11,7,0,9,10,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385834 : Forces 13 101 14 [1,4,12,11,7,0,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316156 : Forces 13 101 13 [1,4,12,11,7,0,9,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385834
  decide +kernel

theorem step316157 : Forces 13 101 13 [1,4,0,11,7,12,9,10,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step316158 : Forces 13 101 13 [1,4,0,11,7,0,9,10,3,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step222711 : Forces 13 101 12 [1,4,0,11,7,0,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316156⟩, True.intro⟩, True.intro⟩, step316157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316159 : Forces 13 101 13 [1,4,0,0,7,11,9,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step423114 : Forces 13 101 15 [1,4,12,0,7,11,9,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423115 : Forces 13 101 15 [1,4,12,14,7,11,9,10,3,0,6,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step423116 : Forces 13 101 15 [1,4,12,0,7,11,9,10,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385835 : Forces 13 101 14 [1,4,12,0,7,11,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316160 : Forces 13 101 13 [1,4,12,0,7,11,9,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385835
  decide +kernel

theorem step316161 : Forces 13 101 13 [1,4,0,12,7,11,9,10,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step316162 : Forces 13 101 13 [1,4,0,0,7,11,9,10,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222712 : Forces 13 101 12 [1,4,0,0,7,11,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316160⟩, step316161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222713 : Forces 13 101 12 [1,4,0,0,7,0,9,10,3,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step144437 : Forces 13 101 11 [1,4,0,0,7,0,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222710⟩, step222711⟩, True.intro⟩, step222712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144438 : Forces 13 101 11 [1,4,0,0,7,0,9,0,3,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83493 : Forces 13 101 10 [1,4,0,0,7,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144434⟩, step144435⟩, True.intro⟩, step144436⟩, True.intro⟩, step144437⟩, True.intro⟩, step144438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144439 : Forces 13 101 11 [1,4,0,0,7,0,0,9,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step222714 : Forces 13 101 12 [1,4,10,0,7,0,0,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step222715 : Forces 13 101 12 [1,4,10,11,7,0,0,9,3,0,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a4133c63143188),(5556,p 0x1e318c)] ?_
  decide +kernel

theorem step385836 : Forces 13 101 14 [1,4,10,0,7,11,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447912 : Forces 13 101 17 [1,4,10,13,7,11,0,9,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447913 : Forces 13 101 17 [1,4,10,13,7,11,16,9,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step447914 : Forces 13 101 17 [1,4,10,13,7,11,0,9,3,16,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step440615 : Forces 13 101 16 [1,4,10,13,7,11,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step447912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447913⟩, True.intro⟩, True.intro⟩, step447914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423117 : Forces 13 101 15 [1,4,10,13,7,11,0,9,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440615
  decide +kernel

theorem step385837 : Forces 13 101 14 [1,4,10,13,7,11,0,9,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step423117
  decide +kernel

theorem step447915 : Forces 13 101 17 [1,4,10,0,7,11,13,9,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447916 : Forces 13 101 17 [1,4,10,16,7,11,13,9,3,0,6,2] [] Required := by
  refine collision 2 5 5 8 33 ?_
  decide +kernel

theorem step447917 : Forces 13 101 17 [1,4,10,0,7,11,13,9,3,16,6,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step440616 : Forces 13 101 16 [1,4,10,0,7,11,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step447915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423118 : Forces 13 101 15 [1,4,10,0,7,11,13,9,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step440616
  decide +kernel

theorem step385838 : Forces 13 101 14 [1,4,10,0,7,11,13,9,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step423118
  decide +kernel

theorem step385839 : Forces 13 101 14 [1,4,10,0,7,11,0,9,3,13,6,2] [] Required := by
  refine priced 9998 [(769,p 0x98e730739468a41852082902),(3077,p 0x739c2108)] ?_
  decide +kernel

theorem step316163 : Forces 13 101 13 [1,4,10,0,7,11,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385837⟩, True.intro⟩, True.intro⟩, step385838⟩, True.intro⟩, True.intro⟩, step385839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222716 : Forces 13 101 12 [1,4,10,0,7,11,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316163
  decide +kernel

theorem step385840 : Forces 13 101 14 [1,4,10,0,7,0,11,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step385841 : Forces 13 101 14 [1,4,10,13,7,0,11,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385842 : Forces 13 101 14 [1,4,10,0,7,13,11,9,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step385843 : Forces 13 101 14 [1,4,10,0,7,0,11,9,3,13,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step316164 : Forces 13 101 13 [1,4,10,0,7,0,11,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385841⟩, True.intro⟩, step385842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222717 : Forces 13 101 12 [1,4,10,0,7,0,11,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316164
  decide +kernel

theorem step222718 : Forces 13 101 12 [1,4,10,0,7,0,0,9,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144440 : Forces 13 101 11 [1,4,10,0,7,0,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222715⟩, True.intro⟩, step222716⟩, step222717⟩, True.intro⟩, True.intro⟩, step222718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222719 : Forces 13 101 12 [1,4,0,10,7,0,0,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step385844 : Forces 13 101 14 [1,4,11,10,7,0,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step423119 : Forces 13 101 15 [1,4,11,10,7,13,0,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423120 : Forces 13 101 15 [1,4,11,10,7,13,14,9,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step423121 : Forces 13 101 15 [1,4,11,10,7,13,0,9,3,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step385845 : Forces 13 101 14 [1,4,11,10,7,13,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423120⟩, True.intro⟩, True.intro⟩, step423121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385846 : Forces 13 101 14 [1,4,11,10,7,0,13,9,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step385847 : Forces 13 101 14 [1,4,11,10,7,0,0,9,3,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step316165 : Forces 13 101 13 [1,4,11,10,7,0,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385845⟩, step385846⟩, True.intro⟩, True.intro⟩, step385847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222720 : Forces 13 101 12 [1,4,11,10,7,0,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316165
  decide +kernel

theorem step385848 : Forces 13 101 14 [1,4,0,10,7,11,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385849 : Forces 13 101 14 [1,4,13,10,7,11,0,9,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step423122 : Forces 13 101 15 [1,4,0,10,7,11,13,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423123 : Forces 13 101 15 [1,4,14,10,7,11,13,9,3,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step423124 : Forces 13 101 15 [1,4,0,10,7,11,13,9,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385850 : Forces 13 101 14 [1,4,0,10,7,11,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423125 : Forces 13 101 15 [1,4,0,10,7,11,0,9,3,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step423126 : Forces 13 101 15 [1,4,14,10,7,11,0,9,3,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step423127 : Forces 13 101 15 [1,4,0,10,7,11,14,9,3,13,6,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step385851 : Forces 13 101 14 [1,4,0,10,7,11,0,9,3,13,6,2] [] Required := by
  refine splitGap ?_ step423125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316166 : Forces 13 101 13 [1,4,0,10,7,11,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385850⟩, True.intro⟩, True.intro⟩, step385851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222721 : Forces 13 101 12 [1,4,0,10,7,11,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316166
  decide +kernel

theorem step385852 : Forces 13 101 14 [1,4,0,10,7,0,11,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step385853 : Forces 13 101 14 [1,4,13,10,7,0,11,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385854 : Forces 13 101 14 [1,4,0,10,7,13,11,9,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step385855 : Forces 13 101 14 [1,4,0,10,7,0,11,9,3,13,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step316167 : Forces 13 101 13 [1,4,0,10,7,0,11,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385853⟩, True.intro⟩, True.intro⟩, step385854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222722 : Forces 13 101 12 [1,4,0,10,7,0,11,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316167
  decide +kernel

theorem step222723 : Forces 13 101 12 [1,4,0,10,7,0,0,9,3,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step144441 : Forces 13 101 11 [1,4,0,10,7,0,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222720⟩, True.intro⟩, True.intro⟩, step222721⟩, step222722⟩, True.intro⟩, True.intro⟩, step222723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222724 : Forces 13 101 12 [1,4,0,0,7,10,0,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step385856 : Forces 13 101 14 [1,4,11,0,7,10,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423128 : Forces 13 101 15 [1,4,11,13,7,10,0,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423129 : Forces 13 101 15 [1,4,11,13,7,10,14,9,3,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step423130 : Forces 13 101 15 [1,4,11,13,7,10,0,9,3,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step385857 : Forces 13 101 14 [1,4,11,13,7,10,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423129⟩, True.intro⟩, True.intro⟩, step423130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423131 : Forces 13 101 15 [1,4,11,0,7,10,13,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423132 : Forces 13 101 15 [1,4,11,14,7,10,13,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step423133 : Forces 13 101 15 [1,4,11,0,7,10,13,9,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385858 : Forces 13 101 14 [1,4,11,0,7,10,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385859 : Forces 13 101 14 [1,4,11,0,7,10,0,9,3,13,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step316168 : Forces 13 101 13 [1,4,11,0,7,10,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385857⟩, True.intro⟩, True.intro⟩, step385858⟩, True.intro⟩, True.intro⟩, step385859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222725 : Forces 13 101 12 [1,4,11,0,7,10,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316168
  decide +kernel

theorem step385860 : Forces 13 101 14 [1,4,0,11,7,10,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385861 : Forces 13 101 14 [1,4,13,11,7,10,0,9,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step423134 : Forces 13 101 15 [1,4,0,11,7,10,13,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423135 : Forces 13 101 15 [1,4,14,11,7,10,13,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step423136 : Forces 13 101 15 [1,4,0,11,7,10,13,9,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385862 : Forces 13 101 14 [1,4,0,11,7,10,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423137 : Forces 13 101 15 [1,4,0,11,7,10,0,9,3,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step423138 : Forces 13 101 15 [1,4,14,11,7,10,0,9,3,13,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step423139 : Forces 13 101 15 [1,4,0,11,7,10,14,9,3,13,6,2] [] Required := by
  refine collision 5 7 8 12 24 ?_
  decide +kernel

theorem step385863 : Forces 13 101 14 [1,4,0,11,7,10,0,9,3,13,6,2] [] Required := by
  refine splitGap ?_ step423137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316169 : Forces 13 101 13 [1,4,0,11,7,10,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385862⟩, True.intro⟩, True.intro⟩, step385863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222726 : Forces 13 101 12 [1,4,0,11,7,10,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316169
  decide +kernel

theorem step385864 : Forces 13 101 14 [1,4,0,0,7,10,11,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step385865 : Forces 13 101 14 [1,4,13,0,7,10,11,9,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step385866 : Forces 13 101 14 [1,4,0,13,7,10,11,9,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step385867 : Forces 13 101 14 [1,4,0,0,7,10,11,9,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316170 : Forces 13 101 13 [1,4,0,0,7,10,11,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385865⟩, step385866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222727 : Forces 13 101 12 [1,4,0,0,7,10,11,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316170
  decide +kernel

theorem step222728 : Forces 13 101 12 [1,4,0,0,7,10,0,9,3,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step144442 : Forces 13 101 11 [1,4,0,0,7,10,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222725⟩, step222726⟩, True.intro⟩, True.intro⟩, step222727⟩, True.intro⟩, True.intro⟩, step222728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222729 : Forces 13 101 12 [1,4,0,0,7,0,10,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step385868 : Forces 13 101 14 [1,4,11,0,7,0,10,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step423140 : Forces 13 101 15 [1,4,11,13,7,0,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step423141 : Forces 13 101 15 [1,4,11,13,7,14,10,9,3,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step423142 : Forces 13 101 15 [1,4,11,13,7,0,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385869 : Forces 13 101 14 [1,4,11,13,7,0,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423143 : Forces 13 101 15 [1,4,11,0,7,13,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423144 : Forces 13 101 15 [1,4,11,14,7,13,10,9,3,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step423145 : Forces 13 101 15 [1,4,11,0,7,13,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385870 : Forces 13 101 14 [1,4,11,0,7,13,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385871 : Forces 13 101 14 [1,4,11,0,7,0,10,9,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316171 : Forces 13 101 13 [1,4,11,0,7,0,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385869⟩, True.intro⟩, step385870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222730 : Forces 13 101 12 [1,4,11,0,7,0,10,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316171
  decide +kernel

theorem step385872 : Forces 13 101 14 [1,4,0,11,7,0,10,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step385873 : Forces 13 101 14 [1,4,13,11,7,0,10,9,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step423146 : Forces 13 101 15 [1,4,0,11,7,13,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423147 : Forces 13 101 15 [1,4,14,11,7,13,10,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423148 : Forces 13 101 15 [1,4,0,11,7,13,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385874 : Forces 13 101 14 [1,4,0,11,7,13,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385875 : Forces 13 101 14 [1,4,0,11,7,0,10,9,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316172 : Forces 13 101 13 [1,4,0,11,7,0,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385873⟩, True.intro⟩, True.intro⟩, step385874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222731 : Forces 13 101 12 [1,4,0,11,7,0,10,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316172
  decide +kernel

theorem step385876 : Forces 13 101 14 [1,4,0,0,7,11,10,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step385877 : Forces 13 101 14 [1,4,13,0,7,11,10,9,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step423149 : Forces 13 101 15 [1,4,0,13,7,11,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423150 : Forces 13 101 15 [1,4,14,13,7,11,10,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423151 : Forces 13 101 15 [1,4,0,13,7,11,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385878 : Forces 13 101 14 [1,4,0,13,7,11,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385879 : Forces 13 101 14 [1,4,0,0,7,11,10,9,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316173 : Forces 13 101 13 [1,4,0,0,7,11,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385877⟩, step385878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222732 : Forces 13 101 12 [1,4,0,0,7,11,10,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316173
  decide +kernel

theorem step222733 : Forces 13 101 12 [1,4,0,0,7,0,10,9,3,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step144443 : Forces 13 101 11 [1,4,0,0,7,0,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222730⟩, step222731⟩, True.intro⟩, step222732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144444 : Forces 13 101 11 [1,4,0,0,7,0,0,9,3,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step83494 : Forces 13 101 10 [1,4,0,0,7,0,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step144439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144440⟩, step144441⟩, True.intro⟩, step144442⟩, step144443⟩, True.intro⟩, True.intro⟩, step144444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83495 : Forces 13 101 10 [1,4,0,0,7,0,0,0,3,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step83496 : Forces 13 101 10 [1,4,0,0,0,7,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101

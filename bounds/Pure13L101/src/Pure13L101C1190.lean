import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step137499 : Forces 13 101 11 [1,7,0,0,3,0,9,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step214253 : Forces 13 101 12 [1,7,10,0,3,0,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step306754 : Forces 13 101 13 [1,7,10,11,3,0,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step306755 : Forces 13 101 13 [1,7,10,11,3,12,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step306756 : Forces 13 101 13 [1,7,10,11,3,0,9,12,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step306757 : Forces 13 101 13 [1,7,10,11,3,0,9,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step214254 : Forces 13 101 12 [1,7,10,11,3,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306755⟩, True.intro⟩, step306756⟩, True.intro⟩, step306757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306758 : Forces 13 101 13 [1,7,10,0,3,11,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306759 : Forces 13 101 13 [1,7,10,12,3,11,9,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x64c524c9483894184a0a),(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step306760 : Forces 13 101 13 [1,7,10,0,3,11,9,12,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step306761 : Forces 13 101 13 [1,7,10,0,3,11,9,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step214255 : Forces 13 101 12 [1,7,10,0,3,11,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306760⟩, True.intro⟩, step306761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306762 : Forces 13 101 13 [1,7,10,0,3,0,9,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306763 : Forces 13 101 13 [1,7,10,12,3,0,9,11,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step379395 : Forces 13 101 14 [1,7,10,0,3,12,9,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step379396 : Forces 13 101 14 [1,7,10,13,3,12,9,11,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step379397 : Forces 13 101 14 [1,7,10,0,3,12,9,11,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306764 : Forces 13 101 13 [1,7,10,0,3,12,9,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step379395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306765 : Forces 13 101 13 [1,7,10,0,3,0,9,11,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step214256 : Forces 13 101 12 [1,7,10,0,3,0,9,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step306762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306763⟩, True.intro⟩, step306764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214257 : Forces 13 101 12 [1,7,10,0,3,0,9,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137500 : Forces 13 101 11 [1,7,10,0,3,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214254⟩, True.intro⟩, step214255⟩, True.intro⟩, step214256⟩, True.intro⟩, step214257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214258 : Forces 13 101 12 [1,7,0,10,3,0,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step214259 : Forces 13 101 12 [1,7,11,10,3,0,9,0,5,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c89062873103186),(1053,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step306766 : Forces 13 101 13 [1,7,0,10,3,11,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306767 : Forces 13 101 13 [1,7,12,10,3,11,9,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step306768 : Forces 13 101 13 [1,7,0,10,3,11,9,12,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step306769 : Forces 13 101 13 [1,7,0,10,3,11,9,0,5,12,4,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step214260 : Forces 13 101 12 [1,7,0,10,3,11,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306768⟩, True.intro⟩, step306769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306770 : Forces 13 101 13 [1,7,0,10,3,0,9,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step306771 : Forces 13 101 13 [1,7,12,10,3,0,9,11,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step306772 : Forces 13 101 13 [1,7,0,10,3,12,9,11,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306773 : Forces 13 101 13 [1,7,0,10,3,0,9,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step214261 : Forces 13 101 12 [1,7,0,10,3,0,9,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step306770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306771⟩, True.intro⟩, True.intro⟩, step306772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306774 : Forces 13 101 13 [1,7,0,10,3,0,9,0,5,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step306775 : Forces 13 101 13 [1,7,12,10,3,0,9,0,5,11,4,2] [] Required := by
  refine collision 2 4 8 12 22 ?_
  decide +kernel

theorem step306776 : Forces 13 101 13 [1,7,0,10,3,12,9,0,5,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step306777 : Forces 13 101 13 [1,7,0,10,3,0,9,12,5,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step214262 : Forces 13 101 12 [1,7,0,10,3,0,9,0,5,11,4,2] [] Required := by
  refine splitGap ?_ step306774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306775⟩, True.intro⟩, True.intro⟩, step306776⟩, True.intro⟩, step306777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137501 : Forces 13 101 11 [1,7,0,10,3,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214259⟩, True.intro⟩, True.intro⟩, step214260⟩, True.intro⟩, step214261⟩, True.intro⟩, step214262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214263 : Forces 13 101 12 [1,7,0,0,3,10,9,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step214264 : Forces 13 101 12 [1,7,11,0,3,10,9,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step306778 : Forces 13 101 13 [1,7,0,11,3,10,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306779 : Forces 13 101 13 [1,7,12,11,3,10,9,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step306780 : Forces 13 101 13 [1,7,0,11,3,10,9,12,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step306781 : Forces 13 101 13 [1,7,0,11,3,10,9,0,5,12,4,2] [] Required := by
  refine priced 11 [(1,p 0x26420e24318818c2),(2,p 0x26420e1c318818c2),(1,p 0x942018c6)] ?_
  decide +kernel

theorem step214265 : Forces 13 101 12 [1,7,0,11,3,10,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306780⟩, True.intro⟩, step306781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306782 : Forces 13 101 13 [1,7,0,0,3,10,9,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step306783 : Forces 13 101 13 [1,7,12,0,3,10,9,11,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step306784 : Forces 13 101 13 [1,7,0,12,3,10,9,11,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306785 : Forces 13 101 13 [1,7,0,0,3,10,9,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step214266 : Forces 13 101 12 [1,7,0,0,3,10,9,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step306782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306783⟩, step306784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214267 : Forces 13 101 12 [1,7,0,0,3,10,9,0,5,11,4,2] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step137502 : Forces 13 101 11 [1,7,0,0,3,10,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214264⟩, step214265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214266⟩, True.intro⟩, step214267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214268 : Forces 13 101 12 [1,7,0,0,3,0,9,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step214269 : Forces 13 101 12 [1,7,11,0,3,0,9,10,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step306786 : Forces 13 101 13 [1,7,0,11,3,0,9,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step306787 : Forces 13 101 13 [1,7,12,11,3,0,9,10,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step306788 : Forces 13 101 13 [1,7,0,11,3,12,9,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step306789 : Forces 13 101 13 [1,7,0,11,3,0,9,10,5,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step214270 : Forces 13 101 12 [1,7,0,11,3,0,9,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step306786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306787⟩, True.intro⟩, True.intro⟩, step306788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306790 : Forces 13 101 13 [1,7,0,0,3,11,9,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step306791 : Forces 13 101 13 [1,7,12,0,3,11,9,10,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step306792 : Forces 13 101 13 [1,7,0,12,3,11,9,10,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step306793 : Forces 13 101 13 [1,7,0,0,3,11,9,10,5,12,4,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step214271 : Forces 13 101 12 [1,7,0,0,3,11,9,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step306790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306791⟩, step306792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214272 : Forces 13 101 12 [1,7,0,0,3,0,9,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step137503 : Forces 13 101 11 [1,7,0,0,3,0,9,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step214268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214269⟩, step214270⟩, True.intro⟩, step214271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137504 : Forces 13 101 11 [1,7,0,0,3,0,9,0,5,10,4,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step77302 : Forces 13 101 10 [1,7,0,0,3,0,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137500⟩, step137501⟩, True.intro⟩, step137502⟩, True.intro⟩, step137503⟩, True.intro⟩, step137504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137505 : Forces 13 101 11 [1,7,0,0,3,0,0,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step214273 : Forces 13 101 12 [1,7,10,0,3,0,0,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step214274 : Forces 13 101 12 [1,7,10,11,3,0,0,9,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step214275 : Forces 13 101 12 [1,7,10,0,3,11,0,9,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step306794 : Forces 13 101 13 [1,7,10,0,3,0,11,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306795 : Forces 13 101 13 [1,7,10,12,3,0,11,9,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step379398 : Forces 13 101 14 [1,7,10,0,3,12,11,9,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step379399 : Forces 13 101 14 [1,7,10,13,3,12,11,9,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step379400 : Forces 13 101 14 [1,7,10,0,3,12,11,9,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306796 : Forces 13 101 13 [1,7,10,0,3,12,11,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step379398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306797 : Forces 13 101 13 [1,7,10,0,3,0,11,9,5,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step214276 : Forces 13 101 12 [1,7,10,0,3,0,11,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step306794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306795⟩, True.intro⟩, step306796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214277 : Forces 13 101 12 [1,7,10,0,3,0,0,9,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137506 : Forces 13 101 11 [1,7,10,0,3,0,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step214273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214274⟩, True.intro⟩, step214275⟩, step214276⟩, True.intro⟩, True.intro⟩, step214277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214278 : Forces 13 101 12 [1,7,0,10,3,0,0,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step214279 : Forces 13 101 12 [1,7,11,10,3,0,0,9,5,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x32629231482699062873103186),(555,p 0x32629231482689062863103186)] ?_
  decide +kernel

theorem step214280 : Forces 13 101 12 [1,7,0,10,3,11,0,9,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step306798 : Forces 13 101 13 [1,7,0,10,3,0,11,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step306799 : Forces 13 101 13 [1,7,12,10,3,0,11,9,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step306800 : Forces 13 101 13 [1,7,0,10,3,12,11,9,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306801 : Forces 13 101 13 [1,7,0,10,3,0,11,9,5,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step214281 : Forces 13 101 12 [1,7,0,10,3,0,11,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step306798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306799⟩, True.intro⟩, True.intro⟩, step306800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214282 : Forces 13 101 12 [1,7,0,10,3,0,0,9,5,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x1544831431882c518828c2),(2,p 0xf34631418c6)] ?_
  decide +kernel

theorem step137507 : Forces 13 101 11 [1,7,0,10,3,0,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step214278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214279⟩, True.intro⟩, True.intro⟩, step214280⟩, step214281⟩, True.intro⟩, True.intro⟩, step214282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214283 : Forces 13 101 12 [1,7,0,0,3,10,0,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step306802 : Forces 13 101 13 [1,7,11,0,3,10,0,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step306803 : Forces 13 101 13 [1,7,11,12,3,10,0,9,5,0,4,2] [] Required := by
  refine priced 9999 [(455,p 0xc98a48c520a92730939439c8),(454,p 0x64c52462904c939849ca),(227,p 0x32629244739839ca)] ?_
  decide +kernel

theorem step439133 : Forces 13 101 16 [1,7,11,0,3,10,12,9,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step439134 : Forces 13 101 16 [1,7,11,15,3,10,12,9,5,0,4,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step439135 : Forces 13 101 16 [1,7,11,0,3,10,12,9,5,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step419658 : Forces 13 101 15 [1,7,11,0,3,10,12,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step439133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379401 : Forces 13 101 14 [1,7,11,0,3,10,12,9,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step419658
  decide +kernel

theorem step306804 : Forces 13 101 13 [1,7,11,0,3,10,12,9,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step379401
  decide +kernel

theorem step306805 : Forces 13 101 13 [1,7,11,0,3,10,0,9,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step214284 : Forces 13 101 12 [1,7,11,0,3,10,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step306802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306803⟩, True.intro⟩, True.intro⟩, step306804⟩, True.intro⟩, True.intro⟩, step306805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214285 : Forces 13 101 12 [1,7,0,11,3,10,0,9,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step306806 : Forces 13 101 13 [1,7,0,0,3,10,11,9,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step306807 : Forces 13 101 13 [1,7,12,0,3,10,11,9,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step306808 : Forces 13 101 13 [1,7,0,12,3,10,11,9,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step306809 : Forces 13 101 13 [1,7,0,0,3,10,11,9,5,12,4,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step214286 : Forces 13 101 12 [1,7,0,0,3,10,11,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step306806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306807⟩, step306808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214287 : Forces 13 101 12 [1,7,0,0,3,10,0,9,5,11,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x111ce60e728d24318818c2),(1428,p 0xf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step137508 : Forces 13 101 11 [1,7,0,0,3,10,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step214283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214284⟩, step214285⟩, True.intro⟩, True.intro⟩, step214286⟩, True.intro⟩, True.intro⟩, step214287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214288 : Forces 13 101 12 [1,7,0,0,3,0,10,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step214289 : Forces 13 101 12 [1,7,11,0,3,0,10,9,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step214290 : Forces 13 101 12 [1,7,0,11,3,0,10,9,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step214291 : Forces 13 101 12 [1,7,0,0,3,11,10,9,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step214292 : Forces 13 101 12 [1,7,0,0,3,0,10,9,5,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step137509 : Forces 13 101 11 [1,7,0,0,3,0,10,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step214288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214289⟩, step214290⟩, True.intro⟩, step214291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137510 : Forces 13 101 11 [1,7,0,0,3,0,0,9,5,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step77303 : Forces 13 101 10 [1,7,0,0,3,0,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step137505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137506⟩, step137507⟩, True.intro⟩, step137508⟩, step137509⟩, True.intro⟩, True.intro⟩, step137510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77304 : Forces 13 101 10 [1,7,0,0,3,0,0,0,5,9,4,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step36564 : Forces 13 101 9 [1,0,7,0,3,0,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step137511 : Forces 13 101 11 [1,8,7,0,3,0,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step137512 : Forces 13 101 11 [1,8,7,10,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(247,p 0x19314932ca6498a1cc40c61863083182),(123,p 0x193149329a6498a1cc40c61863083182),(247,p 0x64c524ca699262873103186),(618,p 0x1931492699e398a)] ?_
  decide +kernel

theorem step214293 : Forces 13 101 12 [1,8,7,0,3,10,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step214294 : Forces 13 101 12 [1,8,7,11,3,10,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step306810 : Forces 13 101 13 [1,8,7,0,3,10,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306811 : Forces 13 101 13 [1,8,7,12,3,10,11,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step419659 : Forces 13 101 15 [1,8,7,0,3,10,11,12,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419660 : Forces 13 101 15 [1,8,7,14,3,10,11,12,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step419661 : Forces 13 101 15 [1,8,7,0,3,10,11,12,5,14,4,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step379402 : Forces 13 101 14 [1,8,7,0,3,10,11,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step419659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306812 : Forces 13 101 13 [1,8,7,0,3,10,11,12,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step379402
  decide +kernel

theorem step306813 : Forces 13 101 13 [1,8,7,0,3,10,11,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step214295 : Forces 13 101 12 [1,8,7,0,3,10,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306812⟩, True.intro⟩, step306813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214296 : Forces 13 101 12 [1,8,7,0,3,10,0,11,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step214297 : Forces 13 101 12 [1,8,7,0,3,10,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step137513 : Forces 13 101 11 [1,8,7,0,3,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214294⟩, True.intro⟩, True.intro⟩, step214295⟩, step214296⟩, True.intro⟩, step214297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214298 : Forces 13 101 12 [1,8,7,0,3,0,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step214299 : Forces 13 101 12 [1,8,7,11,3,0,10,0,5,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c89062873103186),(1053,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step306814 : Forces 13 101 13 [1,8,7,0,3,11,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306815 : Forces 13 101 13 [1,8,7,12,3,11,10,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step379403 : Forces 13 101 14 [1,8,7,0,3,11,10,12,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step379404 : Forces 13 101 14 [1,8,7,13,3,11,10,12,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step379405 : Forces 13 101 14 [1,8,7,0,3,11,10,12,5,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step306816 : Forces 13 101 13 [1,8,7,0,3,11,10,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step379403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306817 : Forces 13 101 13 [1,8,7,0,3,11,10,0,5,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step214300 : Forces 13 101 12 [1,8,7,0,3,11,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306816⟩, True.intro⟩, step306817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214301 : Forces 13 101 12 [1,8,7,0,3,0,10,11,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step214302 : Forces 13 101 12 [1,8,7,0,3,0,10,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step137514 : Forces 13 101 11 [1,8,7,0,3,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214299⟩, True.intro⟩, step214300⟩, True.intro⟩, step214301⟩, True.intro⟩, step214302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137515 : Forces 13 101 11 [1,8,7,0,3,0,0,10,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137516 : Forces 13 101 11 [1,8,7,0,3,0,0,0,5,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step77305 : Forces 13 101 10 [1,8,7,0,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137512⟩, True.intro⟩, step137513⟩, step137514⟩, step137515⟩, True.intro⟩, step137516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36565 : Forces 13 101 9 [1,8,7,0,3,0,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77305
  decide +kernel

theorem step36566 : Forces 13 101 9 [1,0,7,8,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(227,p 0x3262926534c8314398818c31a3082),(455,p 0x193149329a6418a1cc4162882),(113,p 0x1931492e9a2398a1cc4162882),(114,p 0x1931492a9a2398a1cc4162882),(114,p 0x1931492a9a2398a18c4162882),(113,p 0x193149269a2398a18c4122082),(114,p 0xc98a4934cd18c5122082)] ?_
  decide +kernel

theorem step77306 : Forces 13 101 10 [1,0,7,0,3,8,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step306818 : Forces 13 101 13 [1,9,7,0,3,8,0,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306819 : Forces 13 101 13 [1,9,7,12,3,8,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step379406 : Forces 13 101 14 [1,9,7,0,3,8,12,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379407 : Forces 13 101 14 [1,9,7,13,3,8,12,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step419662 : Forces 13 101 15 [1,9,7,0,3,8,12,13,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419663 : Forces 13 101 15 [1,9,7,14,3,8,12,13,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step419664 : Forces 13 101 15 [1,9,7,0,3,8,12,13,5,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step379408 : Forces 13 101 14 [1,9,7,0,3,8,12,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step419662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379409 : Forces 13 101 14 [1,9,7,0,3,8,12,0,5,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306820 : Forces 13 101 13 [1,9,7,0,3,8,12,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379408⟩, True.intro⟩, step379409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306821 : Forces 13 101 13 [1,9,7,0,3,8,0,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step306822 : Forces 13 101 13 [1,9,7,0,3,8,0,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214303 : Forces 13 101 12 [1,9,7,0,3,8,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306819⟩, True.intro⟩, True.intro⟩, step306820⟩, step306821⟩, True.intro⟩, step306822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137517 : Forces 13 101 11 [1,9,7,0,3,8,0,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step214303
  decide +kernel

theorem step77307 : Forces 13 101 10 [1,9,7,0,3,8,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137517
  decide +kernel

theorem step77308 : Forces 13 101 10 [1,0,7,9,3,8,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step137518 : Forces 13 101 11 [1,0,7,0,3,8,9,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137519 : Forces 13 101 11 [1,10,7,0,3,8,9,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step137520 : Forces 13 101 11 [1,0,7,10,3,8,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step137521 : Forces 13 101 11 [1,0,7,0,3,8,9,10,5,0,4,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a40f1883162882),(357,p 0x19314918a40d18830e1882),(358,p 0x294a0a1082)] ?_
  decide +kernel

theorem step137522 : Forces 13 101 11 [1,0,7,0,3,8,9,0,5,10,4,2] [] Required := by
  refine priced 16 [(1,p 0x32520e210610828f1c83162882),(2,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step77309 : Forces 13 101 10 [1,0,7,0,3,8,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137519⟩, True.intro⟩, step137520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137521⟩, True.intro⟩, step137522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77310 : Forces 13 101 10 [1,0,7,0,3,8,0,9,5,0,4,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step77311 : Forces 13 101 10 [1,0,7,0,3,8,0,0,5,9,4,2] [] Required := by
  refine priced 10001 [(1364,p 0x5d11ce60e728d14830e1882),(454,p 0x1344739839ca18840e1882),(455,p 0x9a239cc14840e1882),(454,p 0x89e39cc14840a1082)] ?_
  decide +kernel

theorem step36567 : Forces 13 101 9 [1,0,7,0,3,8,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step77306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77307⟩, True.intro⟩, step77308⟩, True.intro⟩, True.intro⟩, step77309⟩, step77310⟩, True.intro⟩, step77311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77312 : Forces 13 101 10 [1,0,7,0,3,0,8,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step214304 : Forces 13 101 12 [1,9,7,0,3,0,8,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step214305 : Forces 13 101 12 [1,9,7,11,3,0,8,0,5,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c89062873103186),(1053,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step306823 : Forces 13 101 13 [1,9,7,0,3,11,8,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306824 : Forces 13 101 13 [1,9,7,12,3,11,8,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step306825 : Forces 13 101 13 [1,9,7,0,3,11,8,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step306826 : Forces 13 101 13 [1,9,7,0,3,11,8,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214306 : Forces 13 101 12 [1,9,7,0,3,11,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306825⟩, True.intro⟩, step306826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214307 : Forces 13 101 12 [1,9,7,0,3,0,8,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step214308 : Forces 13 101 12 [1,9,7,0,3,0,8,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137523 : Forces 13 101 11 [1,9,7,0,3,0,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214305⟩, True.intro⟩, step214306⟩, True.intro⟩, step214307⟩, True.intro⟩, step214308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77313 : Forces 13 101 10 [1,9,7,0,3,0,8,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137523
  decide +kernel

theorem step77314 : Forces 13 101 10 [1,0,7,9,3,0,8,0,5,0,4,2] [] Required := by
  refine priced 10004 [(89,p 0x19314932520e4c9314498820c31e3882),(655,p 0x19314932520e448314398818c3162882),(89,p 0x1931492a4a0e448314398818c3162882),(323,p 0xc98a49325071e398a18c4162882),(200,p 0x21080a1082)] ?_
  decide +kernel

theorem step137524 : Forces 13 101 11 [1,0,7,0,3,9,8,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137525 : Forces 13 101 11 [1,10,7,0,3,9,8,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step137526 : Forces 13 101 11 [1,0,7,10,3,9,8,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step137527 : Forces 13 101 11 [1,0,7,0,3,9,8,10,5,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137528 : Forces 13 101 11 [1,0,7,0,3,9,8,0,5,10,4,2] [] Required := by
  refine priced 16 [(1,p 0x32520e210610828f1c83162882),(2,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step77315 : Forces 13 101 10 [1,0,7,0,3,9,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137525⟩, True.intro⟩, step137526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137527⟩, True.intro⟩, step137528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77316 : Forces 13 101 10 [1,0,7,0,3,0,8,9,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step77317 : Forces 13 101 10 [1,0,7,0,3,0,8,0,5,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36568 : Forces 13 101 9 [1,0,7,0,3,0,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step77312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77313⟩, True.intro⟩, step77314⟩, True.intro⟩, step77315⟩, True.intro⟩, step77316⟩, True.intro⟩, step77317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36569 : Forces 13 101 9 [1,0,7,0,3,0,0,8,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step36570 : Forces 13 101 9 [1,0,7,0,3,0,0,0,5,8,4,2] [] Required := by
  refine priced 8 [(1,p 0xaa678e628b14830e1882),(1,p 0x9a278c628b14830e1882)] ?_
  decide +kernel

theorem step16398 : Forces 13 101 8 [1,0,7,0,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step36564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36565⟩, True.intro⟩, step36566⟩, True.intro⟩, step36567⟩, step36568⟩, step36569⟩, True.intro⟩, step36570⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31758 : Forces 13 101 9 [1,3,0,5,0,0,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step31759 : Forces 13 101 9 [1,3,8,5,0,0,6,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step67311 : Forces 13 101 10 [1,3,0,5,8,0,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67312 : Forces 13 101 10 [1,3,9,5,8,0,6,0,7,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step123123 : Forces 13 101 11 [1,3,0,5,8,9,6,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step123124 : Forces 13 101 11 [1,3,10,5,8,9,6,0,7,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123125 : Forces 13 101 11 [1,3,0,5,8,9,6,10,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step123126 : Forces 13 101 11 [1,3,0,5,8,9,6,0,7,10,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step196707 : Forces 13 101 12 [1,3,0,5,8,9,6,0,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step196708 : Forces 13 101 12 [1,3,11,5,8,9,6,0,7,0,10,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step196709 : Forces 13 101 12 [1,3,0,5,8,9,6,11,7,0,10,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step196710 : Forces 13 101 12 [1,3,0,5,8,9,6,0,7,11,10,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step123127 : Forces 13 101 11 [1,3,0,5,8,9,6,0,7,0,10,2] [] Required := by
  refine splitGap ?_ step196707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196709⟩, True.intro⟩, step196710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67313 : Forces 13 101 10 [1,3,0,5,8,9,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step123123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123125⟩, True.intro⟩, step123126⟩, step123127⟩, True.intro⟩
  decide +kernel

theorem step67314 : Forces 13 101 10 [1,3,0,5,8,0,6,9,7,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step123128 : Forces 13 101 11 [1,3,0,5,8,0,6,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123129 : Forces 13 101 11 [1,3,10,5,8,0,6,0,7,9,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step123130 : Forces 13 101 11 [1,3,0,5,8,10,6,0,7,9,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step123131 : Forces 13 101 11 [1,3,0,5,8,0,6,10,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step196711 : Forces 13 101 12 [1,3,0,5,8,0,6,0,7,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196712 : Forces 13 101 12 [1,3,11,5,8,0,6,0,7,9,10,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step196713 : Forces 13 101 12 [1,3,0,5,8,11,6,0,7,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step196714 : Forces 13 101 12 [1,3,0,5,8,0,6,11,7,9,10,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step123132 : Forces 13 101 11 [1,3,0,5,8,0,6,0,7,9,10,2] [] Required := by
  refine splitGap ?_ step196711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196712⟩, True.intro⟩, True.intro⟩, step196713⟩, True.intro⟩, step196714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67315 : Forces 13 101 10 [1,3,0,5,8,0,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step123128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123129⟩, True.intro⟩, True.intro⟩, step123130⟩, True.intro⟩, step123131⟩, True.intro⟩, True.intro⟩, step123132⟩, True.intro⟩
  decide +kernel

theorem step123133 : Forces 13 101 11 [1,3,0,5,8,0,6,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123134 : Forces 13 101 11 [1,3,10,5,8,0,6,0,7,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step286063 : Forces 13 101 13 [1,3,0,5,8,10,6,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286064 : Forces 13 101 13 [1,3,12,5,8,10,6,0,7,0,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step286065 : Forces 13 101 13 [1,3,0,5,8,10,6,12,7,0,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step286066 : Forces 13 101 13 [1,3,0,5,8,10,6,0,7,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step196715 : Forces 13 101 12 [1,3,0,5,8,10,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step286063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286065⟩, True.intro⟩, step286066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123135 : Forces 13 101 11 [1,3,0,5,8,10,6,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196715
  decide +kernel

theorem step123136 : Forces 13 101 11 [1,3,0,5,8,0,6,10,7,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step286067 : Forces 13 101 13 [1,3,0,5,8,0,6,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286068 : Forces 13 101 13 [1,3,12,5,8,0,6,0,7,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286069 : Forces 13 101 13 [1,3,0,5,8,12,6,0,7,10,9,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step286070 : Forces 13 101 13 [1,3,0,5,8,0,6,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196716 : Forces 13 101 12 [1,3,0,5,8,0,6,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step286067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286068⟩, True.intro⟩, True.intro⟩, step286069⟩, True.intro⟩, step286070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123137 : Forces 13 101 11 [1,3,0,5,8,0,6,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196716
  decide +kernel

theorem step67316 : Forces 13 101 10 [1,3,0,5,8,0,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step123133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123134⟩, True.intro⟩, True.intro⟩, step123135⟩, True.intro⟩, step123136⟩, True.intro⟩, step123137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31760 : Forces 13 101 9 [1,3,0,5,8,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step67311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67312⟩, True.intro⟩, True.intro⟩, step67313⟩, True.intro⟩, step67314⟩, True.intro⟩, step67315⟩, step67316⟩, True.intro⟩
  decide +kernel

theorem step67317 : Forces 13 101 10 [1,3,0,5,0,8,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step67318 : Forces 13 101 10 [1,3,9,5,0,8,6,0,7,0,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step67319 : Forces 13 101 10 [1,3,0,5,9,8,6,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step123138 : Forces 13 101 11 [1,3,0,5,0,8,6,9,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123139 : Forces 13 101 11 [1,3,10,5,0,8,6,9,7,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123140 : Forces 13 101 11 [1,3,0,5,10,8,6,9,7,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123141 : Forces 13 101 11 [1,3,0,5,0,8,6,9,7,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step196717 : Forces 13 101 12 [1,3,0,5,0,8,6,9,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196718 : Forces 13 101 12 [1,3,11,5,0,8,6,9,7,0,10,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step196719 : Forces 13 101 12 [1,3,0,5,11,8,6,9,7,0,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step196720 : Forces 13 101 12 [1,3,0,5,0,8,6,9,7,11,10,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step123142 : Forces 13 101 11 [1,3,0,5,0,8,6,9,7,0,10,2] [] Required := by
  refine splitGap ?_ step196717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196718⟩, True.intro⟩, step196719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67320 : Forces 13 101 10 [1,3,0,5,0,8,6,9,7,0,0,2] [] Required := by
  refine splitGap ?_ step123138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123139⟩, True.intro⟩, step123140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123141⟩, step123142⟩, True.intro⟩
  decide +kernel

theorem step67321 : Forces 13 101 10 [1,3,0,5,0,8,6,0,7,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step123143 : Forces 13 101 11 [1,3,0,5,0,8,6,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step123144 : Forces 13 101 11 [1,3,10,5,0,8,6,0,7,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step286071 : Forces 13 101 13 [1,3,0,5,10,8,6,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286072 : Forces 13 101 13 [1,3,12,5,10,8,6,0,7,0,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step286073 : Forces 13 101 13 [1,3,0,5,10,8,6,12,7,0,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step286074 : Forces 13 101 13 [1,3,0,5,10,8,6,0,7,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step196721 : Forces 13 101 12 [1,3,0,5,10,8,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step286071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286073⟩, True.intro⟩, step286074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123145 : Forces 13 101 11 [1,3,0,5,10,8,6,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196721
  decide +kernel

theorem step286075 : Forces 13 101 13 [1,3,0,5,0,8,6,10,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286076 : Forces 13 101 13 [1,3,12,5,0,8,6,10,7,0,9,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286077 : Forces 13 101 13 [1,3,0,5,12,8,6,10,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step286078 : Forces 13 101 13 [1,3,0,5,0,8,6,10,7,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step196722 : Forces 13 101 12 [1,3,0,5,0,8,6,10,7,0,9,2] [] Required := by
  refine splitGap ?_ step286075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286076⟩, True.intro⟩, step286077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123146 : Forces 13 101 11 [1,3,0,5,0,8,6,10,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196722
  decide +kernel

theorem step286079 : Forces 13 101 13 [1,3,0,5,0,8,6,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286080 : Forces 13 101 13 [1,3,12,5,0,8,6,0,7,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286081 : Forces 13 101 13 [1,3,0,5,12,8,6,0,7,10,9,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step286082 : Forces 13 101 13 [1,3,0,5,0,8,6,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196723 : Forces 13 101 12 [1,3,0,5,0,8,6,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step286079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286080⟩, True.intro⟩, step286081⟩, True.intro⟩, True.intro⟩, step286082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123147 : Forces 13 101 11 [1,3,0,5,0,8,6,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196723
  decide +kernel

theorem step67322 : Forces 13 101 10 [1,3,0,5,0,8,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step123143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123144⟩, True.intro⟩, step123145⟩, True.intro⟩, True.intro⟩, step123146⟩, True.intro⟩, step123147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31761 : Forces 13 101 9 [1,3,0,5,0,8,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step67317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67318⟩, True.intro⟩, step67319⟩, True.intro⟩, True.intro⟩, step67320⟩, True.intro⟩, step67321⟩, step67322⟩, True.intro⟩
  decide +kernel

theorem step67323 : Forces 13 101 10 [1,3,0,5,0,0,6,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step67324 : Forces 13 101 10 [1,3,9,5,0,0,6,8,7,0,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step67325 : Forces 13 101 10 [1,3,0,5,9,0,6,8,7,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step67326 : Forces 13 101 10 [1,3,0,5,0,9,6,8,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step67327 : Forces 13 101 10 [1,3,0,5,0,0,6,8,7,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step123148 : Forces 13 101 11 [1,3,0,5,0,0,6,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step123149 : Forces 13 101 11 [1,3,10,5,0,0,6,8,7,0,9,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step123150 : Forces 13 101 11 [1,3,0,5,10,0,6,8,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step286083 : Forces 13 101 13 [1,3,0,5,0,10,6,8,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286084 : Forces 13 101 13 [1,3,12,5,0,10,6,8,7,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step286085 : Forces 13 101 13 [1,3,0,5,12,10,6,8,7,0,9,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step286086 : Forces 13 101 13 [1,3,0,5,0,10,6,8,7,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step196724 : Forces 13 101 12 [1,3,0,5,0,10,6,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step286083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286084⟩, True.intro⟩, step286085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123151 : Forces 13 101 11 [1,3,0,5,0,10,6,8,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196724
  decide +kernel

theorem step123152 : Forces 13 101 11 [1,3,0,5,0,0,6,8,7,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step67328 : Forces 13 101 10 [1,3,0,5,0,0,6,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step123148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123149⟩, True.intro⟩, step123150⟩, step123151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31762 : Forces 13 101 9 [1,3,0,5,0,0,6,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step67323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67324⟩, True.intro⟩, step67325⟩, step67326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67327⟩, step67328⟩, True.intro⟩
  decide +kernel

theorem step67329 : Forces 13 101 10 [1,3,0,5,0,0,6,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67330 : Forces 13 101 10 [1,3,9,5,0,0,6,0,7,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a499283913c52902946),(1,p 0x64c5a899283913c52902946)] ?_
  decide +kernel

theorem step123153 : Forces 13 101 11 [1,3,0,5,9,0,6,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123154 : Forces 13 101 11 [1,3,10,5,9,0,6,0,7,8,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step196725 : Forces 13 101 12 [1,3,0,5,9,10,6,0,7,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step196726 : Forces 13 101 12 [1,3,11,5,9,10,6,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step196727 : Forces 13 101 12 [1,3,0,5,9,10,6,11,7,8,0,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step196728 : Forces 13 101 12 [1,3,0,5,9,10,6,0,7,8,11,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step123155 : Forces 13 101 11 [1,3,0,5,9,10,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step196725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196727⟩, True.intro⟩, True.intro⟩, step196728⟩, True.intro⟩
  decide +kernel

theorem step123156 : Forces 13 101 11 [1,3,0,5,9,0,6,10,7,8,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step196729 : Forces 13 101 12 [1,3,0,5,9,0,6,0,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196730 : Forces 13 101 12 [1,3,11,5,9,0,6,0,7,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196731 : Forces 13 101 12 [1,3,0,5,9,11,6,0,7,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step196732 : Forces 13 101 12 [1,3,0,5,9,0,6,11,7,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step123157 : Forces 13 101 11 [1,3,0,5,9,0,6,0,7,8,10,2] [] Required := by
  refine splitGap ?_ step196729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196730⟩, True.intro⟩, True.intro⟩, step196731⟩, True.intro⟩, step196732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67331 : Forces 13 101 10 [1,3,0,5,9,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step123153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123154⟩, True.intro⟩, True.intro⟩, step123155⟩, True.intro⟩, step123156⟩, True.intro⟩, True.intro⟩, step123157⟩, True.intro⟩
  decide +kernel

theorem step67332 : Forces 13 101 10 [1,3,0,5,0,9,6,0,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step67333 : Forces 13 101 10 [1,3,0,5,0,0,6,9,7,8,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step123158 : Forces 13 101 11 [1,3,0,5,0,0,6,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123159 : Forces 13 101 11 [1,3,10,5,0,0,6,0,7,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step123160 : Forces 13 101 11 [1,3,0,5,10,0,6,0,7,8,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step286087 : Forces 13 101 13 [1,3,0,5,0,10,6,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286088 : Forces 13 101 13 [1,3,12,5,0,10,6,0,7,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286089 : Forces 13 101 13 [1,3,0,5,12,10,6,0,7,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step286090 : Forces 13 101 13 [1,3,0,5,0,10,6,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step196733 : Forces 13 101 12 [1,3,0,5,0,10,6,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step286087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286088⟩, True.intro⟩, step286089⟩, True.intro⟩, True.intro⟩, step286090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123161 : Forces 13 101 11 [1,3,0,5,0,10,6,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196733
  decide +kernel

theorem step123162 : Forces 13 101 11 [1,3,0,5,0,0,6,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step67334 : Forces 13 101 10 [1,3,0,5,0,0,6,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step123158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123159⟩, True.intro⟩, step123160⟩, step123161⟩, True.intro⟩, step123162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31763 : Forces 13 101 9 [1,3,0,5,0,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step67329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67330⟩, True.intro⟩, step67331⟩, step67332⟩, True.intro⟩, step67333⟩, True.intro⟩, True.intro⟩, step67334⟩, True.intro⟩
  decide +kernel

theorem step67335 : Forces 13 101 10 [1,3,0,5,0,0,6,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67336 : Forces 13 101 10 [1,3,9,5,0,0,6,0,7,0,8,2] [] Required := by
  refine priced 10000 [(339,p 0x1931492a4a0e4cf18a40a51852882942),(847,p 0x64c52499283933c62902946),(509,p 0x64b524992838f3452902946),(169,p 0x1321071a294a)] ?_
  decide +kernel

theorem step196734 : Forces 13 101 12 [1,3,0,5,9,0,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196735 : Forces 13 101 12 [1,3,11,5,9,0,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step286091 : Forces 13 101 13 [1,3,0,5,9,11,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286092 : Forces 13 101 13 [1,3,12,5,9,11,6,0,7,0,8,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step286093 : Forces 13 101 13 [1,3,0,5,9,11,6,12,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step286094 : Forces 13 101 13 [1,3,0,5,9,11,6,0,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step196736 : Forces 13 101 12 [1,3,0,5,9,11,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step286091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286093⟩, True.intro⟩, step286094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286095 : Forces 13 101 13 [1,3,0,5,9,0,6,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286096 : Forces 13 101 13 [1,3,12,5,9,0,6,11,7,0,8,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286097 : Forces 13 101 13 [1,3,0,5,9,12,6,11,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step286098 : Forces 13 101 13 [1,3,0,5,9,0,6,11,7,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step196737 : Forces 13 101 12 [1,3,0,5,9,0,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step286095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286096⟩, True.intro⟩, True.intro⟩, step286097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286099 : Forces 13 101 13 [1,3,0,5,9,0,6,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286100 : Forces 13 101 13 [1,3,12,5,9,0,6,0,7,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286101 : Forces 13 101 13 [1,3,0,5,9,12,6,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step286102 : Forces 13 101 13 [1,3,0,5,9,0,6,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196738 : Forces 13 101 12 [1,3,0,5,9,0,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step286099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286100⟩, True.intro⟩, True.intro⟩, step286101⟩, True.intro⟩, step286102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123163 : Forces 13 101 11 [1,3,0,5,9,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step196734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196735⟩, True.intro⟩, True.intro⟩, step196736⟩, True.intro⟩, step196737⟩, True.intro⟩, step196738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67337 : Forces 13 101 10 [1,3,0,5,9,0,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123163
  decide +kernel

theorem step196739 : Forces 13 101 12 [1,3,0,5,0,9,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step196740 : Forces 13 101 12 [1,3,11,5,0,9,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step286103 : Forces 13 101 13 [1,3,0,5,11,9,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286104 : Forces 13 101 13 [1,3,12,5,11,9,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step286105 : Forces 13 101 13 [1,3,0,5,11,9,6,12,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step286106 : Forces 13 101 13 [1,3,0,5,11,9,6,0,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step196741 : Forces 13 101 12 [1,3,0,5,11,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step286103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286105⟩, True.intro⟩, step286106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286107 : Forces 13 101 13 [1,3,0,5,0,9,6,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286108 : Forces 13 101 13 [1,3,12,5,0,9,6,11,7,0,8,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step286109 : Forces 13 101 13 [1,3,0,5,12,9,6,11,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step286110 : Forces 13 101 13 [1,3,0,5,0,9,6,11,7,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step196742 : Forces 13 101 12 [1,3,0,5,0,9,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step286107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286108⟩, True.intro⟩, step286109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286111 : Forces 13 101 13 [1,3,0,5,0,9,6,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286112 : Forces 13 101 13 [1,3,12,5,0,9,6,0,7,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286113 : Forces 13 101 13 [1,3,0,5,12,9,6,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step286114 : Forces 13 101 13 [1,3,0,5,0,9,6,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196743 : Forces 13 101 12 [1,3,0,5,0,9,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step286111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286112⟩, True.intro⟩, step286113⟩, True.intro⟩, True.intro⟩, step286114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123164 : Forces 13 101 11 [1,3,0,5,0,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step196739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196740⟩, True.intro⟩, step196741⟩, True.intro⟩, True.intro⟩, step196742⟩, True.intro⟩, step196743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67338 : Forces 13 101 10 [1,3,0,5,0,9,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123164
  decide +kernel

theorem step196744 : Forces 13 101 12 [1,3,0,5,0,0,6,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step196745 : Forces 13 101 12 [1,3,11,5,0,0,6,9,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step196746 : Forces 13 101 12 [1,3,0,5,11,0,6,9,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step286115 : Forces 13 101 13 [1,3,0,5,0,11,6,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286116 : Forces 13 101 13 [1,3,12,5,0,11,6,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step286117 : Forces 13 101 13 [1,3,0,5,12,11,6,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step286118 : Forces 13 101 13 [1,3,0,5,0,11,6,9,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step196747 : Forces 13 101 12 [1,3,0,5,0,11,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step286115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286116⟩, True.intro⟩, step286117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196748 : Forces 13 101 12 [1,3,0,5,0,0,6,9,7,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step123165 : Forces 13 101 11 [1,3,0,5,0,0,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step196744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196745⟩, True.intro⟩, step196746⟩, step196747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67339 : Forces 13 101 10 [1,3,0,5,0,0,6,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123165
  decide +kernel

theorem step196749 : Forces 13 101 12 [1,3,0,5,0,0,6,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step196750 : Forces 13 101 12 [1,3,11,5,0,0,6,0,7,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196751 : Forces 13 101 12 [1,3,0,5,11,0,6,0,7,9,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step196752 : Forces 13 101 12 [1,3,0,5,0,11,6,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step196753 : Forces 13 101 12 [1,3,0,5,0,0,6,11,7,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step123166 : Forces 13 101 11 [1,3,0,5,0,0,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step196749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196750⟩, True.intro⟩, step196751⟩, step196752⟩, True.intro⟩, step196753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67340 : Forces 13 101 10 [1,3,0,5,0,0,6,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123166
  decide +kernel

theorem step31764 : Forces 13 101 9 [1,3,0,5,0,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step67335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67336⟩, True.intro⟩, step67337⟩, step67338⟩, True.intro⟩, step67339⟩, True.intro⟩, step67340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14352 : Forces 13 101 8 [1,3,0,5,0,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step31758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31759⟩, True.intro⟩, step31760⟩, step31761⟩, True.intro⟩, step31762⟩, True.intro⟩, step31763⟩, step31764⟩, True.intro⟩
  decide +kernel

theorem step31765 : Forces 13 101 9 [1,3,0,5,0,0,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step31766 : Forces 13 101 9 [1,3,8,5,0,0,6,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step67341 : Forces 13 101 10 [1,3,0,5,8,0,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67342 : Forces 13 101 10 [1,3,9,5,8,0,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step123167 : Forces 13 101 11 [1,3,0,5,8,9,6,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step123168 : Forces 13 101 11 [1,3,10,5,8,9,6,0,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step123169 : Forces 13 101 11 [1,3,0,5,8,9,6,10,0,7,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123170 : Forces 13 101 11 [1,3,0,5,8,9,6,0,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step123171 : Forces 13 101 11 [1,3,0,5,8,9,6,0,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step67343 : Forces 13 101 10 [1,3,0,5,8,9,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step123167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123169⟩, step123170⟩, True.intro⟩, step123171⟩, True.intro⟩
  decide +kernel

theorem step123172 : Forces 13 101 11 [1,3,0,5,8,0,6,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123173 : Forces 13 101 11 [1,3,10,5,8,0,6,9,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123174 : Forces 13 101 11 [1,3,0,5,8,10,6,9,0,7,0,2] [] Required := by
  refine priced 9996 [(345,p 0x64c5a8c98940a49c4a4c34518828c2),(345,p 0x64c5a8c94940a49c4a4c34518828c2),(344,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step123175 : Forces 13 101 11 [1,3,0,5,8,0,6,9,10,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step196754 : Forces 13 101 12 [1,3,0,5,8,0,6,9,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step196755 : Forces 13 101 12 [1,3,11,5,8,0,6,9,0,7,10,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196756 : Forces 13 101 12 [1,3,0,5,8,11,6,9,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step196757 : Forces 13 101 12 [1,3,0,5,8,0,6,9,11,7,10,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step123176 : Forces 13 101 11 [1,3,0,5,8,0,6,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step196754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196755⟩, True.intro⟩, True.intro⟩, step196756⟩, True.intro⟩, True.intro⟩, step196757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67344 : Forces 13 101 10 [1,3,0,5,8,0,6,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step123172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123173⟩, True.intro⟩, True.intro⟩, step123174⟩, True.intro⟩, True.intro⟩, step123175⟩, True.intro⟩, step123176⟩, True.intro⟩
  decide +kernel

theorem step123177 : Forces 13 101 11 [1,3,0,5,8,0,6,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123178 : Forces 13 101 11 [1,3,10,5,8,0,6,0,9,7,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step123179 : Forces 13 101 11 [1,3,0,5,8,10,6,0,9,7,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step123180 : Forces 13 101 11 [1,3,0,5,8,0,6,10,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step196758 : Forces 13 101 12 [1,3,0,5,8,0,6,0,9,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196759 : Forces 13 101 12 [1,3,11,5,8,0,6,0,9,7,10,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196760 : Forces 13 101 12 [1,3,0,5,8,11,6,0,9,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step196761 : Forces 13 101 12 [1,3,0,5,8,0,6,11,9,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step123181 : Forces 13 101 11 [1,3,0,5,8,0,6,0,9,7,10,2] [] Required := by
  refine splitGap ?_ step196758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196759⟩, True.intro⟩, True.intro⟩, step196760⟩, True.intro⟩, step196761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67345 : Forces 13 101 10 [1,3,0,5,8,0,6,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step123177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123178⟩, True.intro⟩, True.intro⟩, step123179⟩, True.intro⟩, step123180⟩, True.intro⟩, True.intro⟩, step123181⟩, True.intro⟩
  decide +kernel

theorem step123182 : Forces 13 101 11 [1,3,0,5,8,0,6,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123183 : Forces 13 101 11 [1,3,10,5,8,0,6,0,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step123184 : Forces 13 101 11 [1,3,0,5,8,10,6,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step123185 : Forces 13 101 11 [1,3,0,5,8,0,6,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step286119 : Forces 13 101 13 [1,3,0,5,8,0,6,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286120 : Forces 13 101 13 [1,3,12,5,8,0,6,0,10,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step286121 : Forces 13 101 13 [1,3,0,5,8,12,6,0,10,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step286122 : Forces 13 101 13 [1,3,0,5,8,0,6,12,10,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step196762 : Forces 13 101 12 [1,3,0,5,8,0,6,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step286119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286120⟩, True.intro⟩, True.intro⟩, step286121⟩, True.intro⟩, step286122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123186 : Forces 13 101 11 [1,3,0,5,8,0,6,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step196762
  decide +kernel

theorem step67346 : Forces 13 101 10 [1,3,0,5,8,0,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step123182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123183⟩, True.intro⟩, True.intro⟩, step123184⟩, True.intro⟩, step123185⟩, step123186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31767 : Forces 13 101 9 [1,3,0,5,8,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step67341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67342⟩, True.intro⟩, True.intro⟩, step67343⟩, True.intro⟩, step67344⟩, step67345⟩, True.intro⟩, step67346⟩, True.intro⟩
  decide +kernel

theorem step67347 : Forces 13 101 10 [1,3,0,5,0,8,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step67348 : Forces 13 101 10 [1,3,9,5,0,8,6,0,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step67349 : Forces 13 101 10 [1,3,0,5,9,8,6,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step123187 : Forces 13 101 11 [1,3,0,5,0,8,6,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123188 : Forces 13 101 11 [1,3,10,5,0,8,6,9,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123189 : Forces 13 101 11 [1,3,0,5,10,8,6,9,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123190 : Forces 13 101 11 [1,3,0,5,0,8,6,9,10,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step196763 : Forces 13 101 12 [1,3,0,5,0,8,6,9,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step196764 : Forces 13 101 12 [1,3,11,5,0,8,6,9,0,7,10,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196765 : Forces 13 101 12 [1,3,0,5,11,8,6,9,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step196766 : Forces 13 101 12 [1,3,0,5,0,8,6,9,11,7,10,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step123191 : Forces 13 101 11 [1,3,0,5,0,8,6,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step196763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196764⟩, True.intro⟩, step196765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67350 : Forces 13 101 10 [1,3,0,5,0,8,6,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step123187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123188⟩, True.intro⟩, step123189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123190⟩, True.intro⟩, step123191⟩, True.intro⟩
  decide +kernel

theorem step67351 : Forces 13 101 10 [1,3,0,5,0,8,6,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step123192 : Forces 13 101 11 [1,3,0,5,0,8,6,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step123193 : Forces 13 101 11 [1,3,10,5,0,8,6,0,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step123194 : Forces 13 101 11 [1,3,0,5,10,8,6,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step123195 : Forces 13 101 11 [1,3,0,5,0,8,6,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step286123 : Forces 13 101 13 [1,3,0,5,0,8,6,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286124 : Forces 13 101 13 [1,3,12,5,0,8,6,0,10,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step286125 : Forces 13 101 13 [1,3,0,5,12,8,6,0,10,7,9,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step286126 : Forces 13 101 13 [1,3,0,5,0,8,6,12,10,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step196767 : Forces 13 101 12 [1,3,0,5,0,8,6,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step286123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286124⟩, True.intro⟩, step286125⟩, True.intro⟩, True.intro⟩, step286126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123196 : Forces 13 101 11 [1,3,0,5,0,8,6,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step196767
  decide +kernel

theorem step67352 : Forces 13 101 10 [1,3,0,5,0,8,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step123192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123193⟩, True.intro⟩, step123194⟩, True.intro⟩, True.intro⟩, step123195⟩, step123196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31768 : Forces 13 101 9 [1,3,0,5,0,8,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step67347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67348⟩, True.intro⟩, step67349⟩, True.intro⟩, True.intro⟩, step67350⟩, step67351⟩, True.intro⟩, step67352⟩, True.intro⟩
  decide +kernel

theorem step67353 : Forces 13 101 10 [1,3,0,5,0,0,6,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step67354 : Forces 13 101 10 [1,3,9,5,0,0,6,8,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step67355 : Forces 13 101 10 [1,3,0,5,9,0,6,8,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step123197 : Forces 13 101 11 [1,3,0,5,0,9,6,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123198 : Forces 13 101 11 [1,3,10,5,0,9,6,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step123199 : Forces 13 101 11 [1,3,0,5,10,9,6,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step123200 : Forces 13 101 11 [1,3,0,5,0,9,6,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step196768 : Forces 13 101 12 [1,3,0,5,0,9,6,8,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step196769 : Forces 13 101 12 [1,3,11,5,0,9,6,8,0,7,10,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step366887 : Forces 13 101 14 [1,3,0,5,11,9,6,8,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step366888 : Forces 13 101 14 [1,3,13,5,11,9,6,8,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366889 : Forces 13 101 14 [1,3,0,5,11,9,6,8,13,7,10,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step286127 : Forces 13 101 13 [1,3,0,5,11,9,6,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step366887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196770 : Forces 13 101 12 [1,3,0,5,11,9,6,8,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step286127
  decide +kernel

theorem step196771 : Forces 13 101 12 [1,3,0,5,0,9,6,8,11,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123201 : Forces 13 101 11 [1,3,0,5,0,9,6,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step196768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196769⟩, True.intro⟩, step196770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67356 : Forces 13 101 10 [1,3,0,5,0,9,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step123197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123198⟩, True.intro⟩, step123199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123200⟩, True.intro⟩, step123201⟩, True.intro⟩
  decide +kernel

theorem step67357 : Forces 13 101 10 [1,3,0,5,0,0,6,8,9,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step123202 : Forces 13 101 11 [1,3,0,5,0,0,6,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step123203 : Forces 13 101 11 [1,3,10,5,0,0,6,8,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step286128 : Forces 13 101 13 [1,3,0,5,10,0,6,8,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step286129 : Forces 13 101 13 [1,3,12,5,10,0,6,8,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step286130 : Forces 13 101 13 [1,3,0,5,10,12,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step286131 : Forces 13 101 13 [1,3,0,5,10,0,6,8,12,7,9,2] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step196772 : Forces 13 101 12 [1,3,0,5,10,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step286128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286129⟩, True.intro⟩, True.intro⟩, step286130⟩, True.intro⟩, True.intro⟩, step286131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123204 : Forces 13 101 11 [1,3,0,5,10,0,6,8,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step196772
  decide +kernel

theorem step123205 : Forces 13 101 11 [1,3,0,5,0,10,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step123206 : Forces 13 101 11 [1,3,0,5,0,0,6,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step67358 : Forces 13 101 10 [1,3,0,5,0,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step123202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123203⟩, True.intro⟩, step123204⟩, step123205⟩, True.intro⟩, True.intro⟩, step123206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31769 : Forces 13 101 9 [1,3,0,5,0,0,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step67353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67354⟩, True.intro⟩, step67355⟩, step67356⟩, True.intro⟩, True.intro⟩, step67357⟩, True.intro⟩, step67358⟩, True.intro⟩
  decide +kernel

theorem step67359 : Forces 13 101 10 [1,3,0,5,0,0,6,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67360 : Forces 13 101 10 [1,3,9,5,0,0,6,0,8,7,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a499283913c52902946),(1,p 0x64c5a899283913c52902946)] ?_
  decide +kernel

theorem step123207 : Forces 13 101 11 [1,3,0,5,9,0,6,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123208 : Forces 13 101 11 [1,3,10,5,9,0,6,0,8,7,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step196773 : Forces 13 101 12 [1,3,0,5,9,10,6,0,8,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step196774 : Forces 13 101 12 [1,3,11,5,9,10,6,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step196775 : Forces 13 101 12 [1,3,0,5,9,10,6,11,8,7,0,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step286132 : Forces 13 101 13 [1,3,0,5,9,10,6,0,8,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step286133 : Forces 13 101 13 [1,3,12,5,9,10,6,0,8,7,11,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286134 : Forces 13 101 13 [1,3,0,5,9,10,6,12,8,7,11,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step196776 : Forces 13 101 12 [1,3,0,5,9,10,6,0,8,7,11,2] [] Required := by
  refine splitGap ?_ step286132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123209 : Forces 13 101 11 [1,3,0,5,9,10,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step196773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196775⟩, True.intro⟩, True.intro⟩, step196776⟩, True.intro⟩
  decide +kernel

theorem step123210 : Forces 13 101 11 [1,3,0,5,9,0,6,10,8,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step196777 : Forces 13 101 12 [1,3,0,5,9,0,6,0,8,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196778 : Forces 13 101 12 [1,3,11,5,9,0,6,0,8,7,10,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196779 : Forces 13 101 12 [1,3,0,5,9,11,6,0,8,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step196780 : Forces 13 101 12 [1,3,0,5,9,0,6,11,8,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123211 : Forces 13 101 11 [1,3,0,5,9,0,6,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step196777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196778⟩, True.intro⟩, True.intro⟩, step196779⟩, True.intro⟩, step196780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67361 : Forces 13 101 10 [1,3,0,5,9,0,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step123207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123208⟩, True.intro⟩, True.intro⟩, step123209⟩, True.intro⟩, step123210⟩, True.intro⟩, True.intro⟩, step123211⟩, True.intro⟩
  decide +kernel

theorem step67362 : Forces 13 101 10 [1,3,0,5,0,9,6,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step67363 : Forces 13 101 10 [1,3,0,5,0,0,6,9,8,7,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step123212 : Forces 13 101 11 [1,3,0,5,0,0,6,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123213 : Forces 13 101 11 [1,3,10,5,0,0,6,0,8,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step123214 : Forces 13 101 11 [1,3,0,5,10,0,6,0,8,7,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step123215 : Forces 13 101 11 [1,3,0,5,0,10,6,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step123216 : Forces 13 101 11 [1,3,0,5,0,0,6,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step67364 : Forces 13 101 10 [1,3,0,5,0,0,6,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step123212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123213⟩, True.intro⟩, step123214⟩, step123215⟩, True.intro⟩, step123216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31770 : Forces 13 101 9 [1,3,0,5,0,0,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step67359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67360⟩, True.intro⟩, step67361⟩, step67362⟩, True.intro⟩, step67363⟩, True.intro⟩, True.intro⟩, step67364⟩, True.intro⟩
  decide +kernel

theorem step67365 : Forces 13 101 10 [1,3,0,5,0,0,6,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67366 : Forces 13 101 10 [1,3,9,5,0,0,6,0,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step196781 : Forces 13 101 12 [1,3,0,5,9,0,6,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step196782 : Forces 13 101 12 [1,3,11,5,9,0,6,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step196783 : Forces 13 101 12 [1,3,0,5,9,11,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196784 : Forces 13 101 12 [1,3,0,5,9,0,6,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step286135 : Forces 13 101 13 [1,3,0,5,9,0,6,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286136 : Forces 13 101 13 [1,3,12,5,9,0,6,0,11,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286137 : Forces 13 101 13 [1,3,0,5,9,12,6,0,11,7,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step286138 : Forces 13 101 13 [1,3,0,5,9,0,6,12,11,7,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step196785 : Forces 13 101 12 [1,3,0,5,9,0,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step286135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286136⟩, True.intro⟩, True.intro⟩, step286137⟩, True.intro⟩, step286138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123217 : Forces 13 101 11 [1,3,0,5,9,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step196781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196782⟩, True.intro⟩, True.intro⟩, step196783⟩, True.intro⟩, step196784⟩, step196785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67367 : Forces 13 101 10 [1,3,0,5,9,0,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step123217
  decide +kernel

theorem step67368 : Forces 13 101 10 [1,3,0,5,0,9,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step67369 : Forces 13 101 10 [1,3,0,5,0,0,6,9,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step196786 : Forces 13 101 12 [1,3,0,5,0,0,6,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step196787 : Forces 13 101 12 [1,3,11,5,0,0,6,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step196788 : Forces 13 101 12 [1,3,0,5,11,0,6,0,9,7,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step196789 : Forces 13 101 12 [1,3,0,5,0,11,6,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196790 : Forces 13 101 12 [1,3,0,5,0,0,6,11,9,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step123218 : Forces 13 101 11 [1,3,0,5,0,0,6,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step196786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196787⟩, True.intro⟩, step196788⟩, step196789⟩, True.intro⟩, step196790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67370 : Forces 13 101 10 [1,3,0,5,0,0,6,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step123218
  decide +kernel

theorem step31771 : Forces 13 101 9 [1,3,0,5,0,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step67365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67366⟩, True.intro⟩, step67367⟩, step67368⟩, True.intro⟩, step67369⟩, step67370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14353 : Forces 13 101 8 [1,3,0,5,0,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step31765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31766⟩, True.intro⟩, step31767⟩, step31768⟩, True.intro⟩, step31769⟩, step31770⟩, True.intro⟩, step31771⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35016 : Forces 14 118 11 [1,4,9,0,7,0,3,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step35017 : Forces 14 118 11 [1,4,9,10,7,0,3,0,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step35018 : Forces 14 118 11 [1,4,9,0,7,10,3,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step35019 : Forces 14 118 11 [1,4,9,0,7,0,3,10,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step66641 : Forces 14 118 12 [1,4,9,0,7,0,3,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step66642 : Forces 14 118 12 [1,4,9,11,7,0,3,0,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step66643 : Forces 14 118 12 [1,4,9,0,7,11,3,0,10,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step66644 : Forces 14 118 12 [1,4,9,0,7,0,3,11,10,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step113212 : Forces 14 118 13 [1,4,9,0,7,0,3,0,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113213 : Forces 14 118 13 [1,4,9,12,7,0,3,0,10,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step183282 : Forces 14 118 17 [1,4,9,0,7,12,3,0,10,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step183283 : Forces 14 118 17 [1,4,9,16,7,12,3,0,10,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step183284 : Forces 14 118 17 [1,4,9,0,7,12,3,16,10,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step183285 : Forces 14 118 17 [1,4,9,0,7,12,3,0,10,11,16,6,2] [] Required := by
  refine collision 4 7 10 12 22 ?_
  decide +kernel

theorem step177676 : Forces 14 118 16 [1,4,9,0,7,12,3,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step183282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183284⟩, True.intro⟩, True.intro⟩, step183285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168164 : Forces 14 118 15 [1,4,9,0,7,12,3,0,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step177676
  decide +kernel

theorem step150448 : Forces 14 118 14 [1,4,9,0,7,12,3,0,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168164
  decide +kernel

theorem step113214 : Forces 14 118 13 [1,4,9,0,7,12,3,0,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step150448
  decide +kernel

theorem step183286 : Forces 14 118 17 [1,4,9,0,7,0,3,12,10,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step183287 : Forces 14 118 17 [1,4,9,16,7,0,3,12,10,11,0,6,2] [] Required := by
  refine collision 1 5 6 10 36 ?_
  decide +kernel

theorem step185714 : Forces 14 118 18 [1,4,9,0,7,16,3,12,10,11,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185715 : Forces 14 118 18 [1,4,9,17,7,16,3,12,10,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step185716 : Forces 14 118 18 [1,4,9,0,7,16,3,12,10,11,17,6,2] [] Required := by
  refine collision 6 9 10 13 25 ?_
  decide +kernel

theorem step183288 : Forces 14 118 17 [1,4,9,0,7,16,3,12,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step185714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183289 : Forces 14 118 17 [1,4,9,0,7,0,3,12,10,11,16,6,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step177677 : Forces 14 118 16 [1,4,9,0,7,0,3,12,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step183286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183287⟩, True.intro⟩, step183288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168165 : Forces 14 118 15 [1,4,9,0,7,0,3,12,10,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step177677
  decide +kernel

theorem step150449 : Forces 14 118 14 [1,4,9,0,7,0,3,12,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168165
  decide +kernel

theorem step113215 : Forces 14 118 13 [1,4,9,0,7,0,3,12,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step150449
  decide +kernel

theorem step177678 : Forces 14 118 16 [1,4,9,0,7,0,3,0,10,11,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step177679 : Forces 14 118 16 [1,4,9,15,7,0,3,0,10,11,12,6,2] [] Required := by
  refine collision 2 5 9 13 31 ?_
  decide +kernel

theorem step177680 : Forces 14 118 16 [1,4,9,0,7,15,3,0,10,11,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step177681 : Forces 14 118 16 [1,4,9,0,7,0,3,15,10,11,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step168166 : Forces 14 118 15 [1,4,9,0,7,0,3,0,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step177678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177679⟩, True.intro⟩, step177680⟩, True.intro⟩, step177681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150450 : Forces 14 118 14 [1,4,9,0,7,0,3,0,10,11,12,6,2] [] Required := by
  refine advance 0 3 ?_ step168166
  decide +kernel

theorem step113216 : Forces 14 118 13 [1,4,9,0,7,0,3,0,10,11,12,6,2] [] Required := by
  refine advance 1 3 ?_ step150450
  decide +kernel

theorem step66645 : Forces 14 118 12 [1,4,9,0,7,0,3,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step113212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113213⟩, True.intro⟩, step113214⟩, True.intro⟩, step113215⟩, True.intro⟩, True.intro⟩, step113216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113217 : Forces 14 118 13 [1,4,9,0,7,0,3,0,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step113218 : Forces 14 118 13 [1,4,9,12,7,0,3,0,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step113219 : Forces 14 118 13 [1,4,9,0,7,12,3,0,10,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step113220 : Forces 14 118 13 [1,4,9,0,7,0,3,12,10,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step177682 : Forces 14 118 16 [1,4,9,0,7,0,3,0,10,12,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step177683 : Forces 14 118 16 [1,4,9,15,7,0,3,0,10,12,11,6,2] [] Required := by
  refine collision 2 5 9 13 31 ?_
  decide +kernel

theorem step177684 : Forces 14 118 16 [1,4,9,0,7,15,3,0,10,12,11,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step183290 : Forces 14 118 17 [1,4,9,0,7,0,3,15,10,12,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step183291 : Forces 14 118 17 [1,4,9,16,7,0,3,15,10,12,11,6,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step183292 : Forces 14 118 17 [1,4,9,0,7,16,3,15,10,12,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step177685 : Forces 14 118 16 [1,4,9,0,7,0,3,15,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step183290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183291⟩, True.intro⟩, step183292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168167 : Forces 14 118 15 [1,4,9,0,7,0,3,0,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step177682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177683⟩, True.intro⟩, step177684⟩, True.intro⟩, step177685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150451 : Forces 14 118 14 [1,4,9,0,7,0,3,0,10,12,11,6,2] [] Required := by
  refine advance 0 3 ?_ step168167
  decide +kernel

theorem step113221 : Forces 14 118 13 [1,4,9,0,7,0,3,0,10,12,11,6,2] [] Required := by
  refine advance 1 3 ?_ step150451
  decide +kernel

theorem step66646 : Forces 14 118 12 [1,4,9,0,7,0,3,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step113217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113218⟩, True.intro⟩, step113219⟩, True.intro⟩, step113220⟩, True.intro⟩, step113221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35020 : Forces 14 118 11 [1,4,9,0,7,0,3,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step66641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66642⟩, True.intro⟩, step66643⟩, True.intro⟩, step66644⟩, True.intro⟩, step66645⟩, step66646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66647 : Forces 14 118 12 [1,4,9,0,7,0,3,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step66648 : Forces 14 118 12 [1,4,9,11,7,0,3,0,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step66649 : Forces 14 118 12 [1,4,9,0,7,11,3,0,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step66650 : Forces 14 118 12 [1,4,9,0,7,0,3,11,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step113222 : Forces 14 118 13 [1,4,9,0,7,0,3,0,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113223 : Forces 14 118 13 [1,4,9,12,7,0,3,0,11,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step183293 : Forces 14 118 17 [1,4,9,0,7,12,3,0,11,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step183294 : Forces 14 118 17 [1,4,9,16,7,12,3,0,11,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step183295 : Forces 14 118 17 [1,4,9,0,7,12,3,16,11,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step183296 : Forces 14 118 17 [1,4,9,0,7,12,3,0,11,10,16,6,2] [] Required := by
  refine collision 4 7 10 12 22 ?_
  decide +kernel

theorem step177686 : Forces 14 118 16 [1,4,9,0,7,12,3,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step183293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183295⟩, True.intro⟩, True.intro⟩, step183296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168168 : Forces 14 118 15 [1,4,9,0,7,12,3,0,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step177686
  decide +kernel

theorem step150452 : Forces 14 118 14 [1,4,9,0,7,12,3,0,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168168
  decide +kernel

theorem step113224 : Forces 14 118 13 [1,4,9,0,7,12,3,0,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step150452
  decide +kernel

theorem step183297 : Forces 14 118 17 [1,4,9,0,7,0,3,12,11,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step183298 : Forces 14 118 17 [1,4,9,16,7,0,3,12,11,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step183299 : Forces 14 118 17 [1,4,9,0,7,16,3,12,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step183300 : Forces 14 118 17 [1,4,9,0,7,0,3,12,11,10,16,6,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step177687 : Forces 14 118 16 [1,4,9,0,7,0,3,12,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step183297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183298⟩, True.intro⟩, step183299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168169 : Forces 14 118 15 [1,4,9,0,7,0,3,12,11,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step177687
  decide +kernel

theorem step150453 : Forces 14 118 14 [1,4,9,0,7,0,3,12,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168169
  decide +kernel

theorem step113225 : Forces 14 118 13 [1,4,9,0,7,0,3,12,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step150453
  decide +kernel

theorem step113226 : Forces 14 118 13 [1,4,9,0,7,0,3,0,11,10,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a520e44831468a41852082902),(1,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step66651 : Forces 14 118 12 [1,4,9,0,7,0,3,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step113222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113223⟩, True.intro⟩, step113224⟩, True.intro⟩, step113225⟩, True.intro⟩, True.intro⟩, step113226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66652 : Forces 14 118 12 [1,4,9,0,7,0,3,0,0,10,11,6,2] [] Required := by
  refine priced 33 [(1,p 0xdaa520e44831468a41852082902),(1,p 0xbaa4a0e44831468a41852082902),(2,p 0xbaa4a0e44731458a41842082102),(3,p 0xaa2420e3c63142108)] ?_
  decide +kernel

theorem step35021 : Forces 14 118 11 [1,4,9,0,7,0,3,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step66647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66648⟩, True.intro⟩, step66649⟩, True.intro⟩, step66650⟩, step66651⟩, True.intro⟩, step66652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35022 : Forces 14 118 11 [1,4,9,0,7,0,3,0,0,0,10,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x36ba64a0e44731458a41842082102),(1428,p 0xaa689083873182108)] ?_
  decide +kernel

theorem step18591 : Forces 14 118 10 [1,4,9,0,7,0,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35017⟩, True.intro⟩, step35018⟩, True.intro⟩, step35019⟩, step35020⟩, step35021⟩, step35022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18592 : Forces 14 118 10 [1,4,0,9,7,0,3,0,0,0,0,6,2] [] Required := by
  refine priced 99 [(4,p 0xdb6daa520e4c831441882c518828c2),(1,p 0xdb6daa520e4c831439882c518828c2),(4,p 0xdb6caa520e4c831439882c518828c2),(1,p 0xdb6baa520e44731439882c518828c2),(1,p 0xdb6aa64a0e44731439882c518828c2),(2,p 0x2d6b264210)] ?_
  decide +kernel

theorem step18593 : Forces 14 118 10 [1,4,0,0,7,9,3,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(222,p 0xdb6dae5a0e29061282913c718838c2),(445,p 0xdb6daa520e250610828f2c518828c2),(555,p 0x6d7553210710830b1c318818c2),(334,p 0x36baa890838b1c318818c2)] ?_
  decide +kernel

theorem step35023 : Forces 14 118 11 [1,4,0,0,7,0,3,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step66653 : Forces 14 118 12 [1,4,10,0,7,0,3,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step66654 : Forces 14 118 12 [1,4,10,11,7,0,3,9,0,0,0,6,2] [] Required := by
  refine priced 10001 [(376,p 0x6db6cb4a0524e4c83143988),(422,p 0x6db64a4a0524e4c83143988),(94,p 0x6db5c94a04a4e4473143188),(235,p 0x36caa4a50252722398a),(141,p 0x1b5d5252822398a),(47,p 0x1b55325281e318a),(93,p 0x1b5494a4398c),(47,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step66655 : Forces 14 118 12 [1,4,10,0,7,11,3,9,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step66656 : Forces 14 118 12 [1,4,10,0,7,0,3,9,11,0,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x36d96a48a520528e4c831468a41852082902),(455,p 0x36b94a4911cc5162106),(227,p 0xd94a5073182908),(1136,p 0x2e5294)] ?_
  decide +kernel

theorem step66657 : Forces 14 118 12 [1,4,10,0,7,0,3,9,0,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step66658 : Forces 14 118 12 [1,4,10,0,7,0,3,9,0,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0xa9294873182108),(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step35024 : Forces 14 118 11 [1,4,10,0,7,0,3,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step66653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66654⟩, True.intro⟩, step66655⟩, True.intro⟩, True.intro⟩, step66656⟩, step66657⟩, step66658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35025 : Forces 14 118 11 [1,4,0,10,7,0,3,9,0,0,0,6,2] [] Required := by
  refine priced 9997 [(357,p 0x6db6cb4a05a4e4c831441882c518828c2),(714,p 0x6db5ca4a0524e4c831439882c518828c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step35026 : Forces 14 118 11 [1,4,0,0,7,10,3,9,0,0,0,6,2] [] Required := by
  refine priced 10000 [(189,p 0x36db65250292712930f2c518828c2),(377,p 0x36db25250292712930f2c518828c2),(189,p 0x36db25250292712930f2c418820c2),(94,p 0x1b6d5252812938b24418820c2),(189,p 0x1b655252812938b24418820c2),(377,p 0x1b655252812938b24318818c2),(94,p 0x1b5d5252812938b24318818c2)] ?_
  decide +kernel

theorem step66659 : Forces 14 118 12 [1,4,0,0,7,0,3,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step150454 : Forces 14 118 14 [1,4,11,0,7,0,3,9,10,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step150455 : Forces 14 118 14 [1,4,11,13,7,0,3,9,10,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x36d96a48a520528e4c83143188),(1,p 0x6d529491e318a),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step150456 : Forces 14 118 14 [1,4,11,0,7,13,3,9,10,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step168170 : Forces 14 118 15 [1,4,11,0,7,0,3,9,10,13,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step168171 : Forces 14 118 15 [1,4,11,14,7,0,3,9,10,13,0,6,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step168172 : Forces 14 118 15 [1,4,11,0,7,14,3,9,10,13,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a868a41842082102),(1,p 0x356b122106)] ?_
  decide +kernel

theorem step168173 : Forces 14 118 15 [1,4,11,0,7,0,3,9,10,13,14,6,2] [] Required := by
  refine collision 6 9 10 13 22 ?_
  decide +kernel

theorem step150457 : Forces 14 118 14 [1,4,11,0,7,0,3,9,10,13,0,6,2] [] Required := by
  refine splitGap ?_ step168170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168171⟩, True.intro⟩, step168172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150458 : Forces 14 118 14 [1,4,11,0,7,0,3,9,10,0,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step113227 : Forces 14 118 13 [1,4,11,0,7,0,3,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step150454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150455⟩, True.intro⟩, step150456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150457⟩, step150458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66660 : Forces 14 118 12 [1,4,11,0,7,0,3,9,10,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step113227
  decide +kernel

theorem step66661 : Forces 14 118 12 [1,4,0,11,7,0,3,9,10,0,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x36d9aa48b5205a8e4c831439882c518828c2),(833,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step66662 : Forces 14 118 12 [1,4,0,0,7,11,3,9,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step66663 : Forces 14 118 12 [1,4,0,0,7,0,3,9,10,11,0,6,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step66664 : Forces 14 118 12 [1,4,0,0,7,0,3,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step35027 : Forces 14 118 11 [1,4,0,0,7,0,3,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step66659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66660⟩, step66661⟩, True.intro⟩, step66662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66663⟩, step66664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66665 : Forces 14 118 12 [1,4,0,0,7,0,3,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150459 : Forces 14 118 14 [1,4,11,0,7,0,3,9,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step150460 : Forces 14 118 14 [1,4,11,13,7,0,3,9,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step150461 : Forces 14 118 14 [1,4,11,0,7,13,3,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step168174 : Forces 14 118 15 [1,4,11,0,7,0,3,9,13,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step168175 : Forces 14 118 15 [1,4,11,14,7,0,3,9,13,10,0,6,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step168176 : Forces 14 118 15 [1,4,11,0,7,14,3,9,13,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50b5a468a41852082902),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step168177 : Forces 14 118 15 [1,4,11,0,7,0,3,9,13,10,14,6,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step150462 : Forces 14 118 14 [1,4,11,0,7,0,3,9,13,10,0,6,2] [] Required := by
  refine splitGap ?_ step168174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168175⟩, True.intro⟩, step168176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168178 : Forces 14 118 15 [1,4,11,0,7,0,3,9,0,10,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step168179 : Forces 14 118 15 [1,4,11,14,7,0,3,9,0,10,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step168180 : Forces 14 118 15 [1,4,11,0,7,14,3,9,0,10,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step168181 : Forces 14 118 15 [1,4,11,0,7,0,3,9,14,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step150463 : Forces 14 118 14 [1,4,11,0,7,0,3,9,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step168178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168179⟩, True.intro⟩, step168180⟩, True.intro⟩, True.intro⟩, step168181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113228 : Forces 14 118 13 [1,4,11,0,7,0,3,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step150459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150460⟩, True.intro⟩, step150461⟩, True.intro⟩, True.intro⟩, step150462⟩, True.intro⟩, step150463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66666 : Forces 14 118 12 [1,4,11,0,7,0,3,9,0,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step113228
  decide +kernel

theorem step66667 : Forces 14 118 12 [1,4,0,11,7,0,3,9,0,10,0,6,2] [] Required := by
  refine priced 10001 [(654,p 0x366ad46cb4a0524e4c831441882c518828c2),(65,p 0x366ad45ca4a0524e44831439882c518828c2),(327,p 0x366ad454a4a0524e44831439882c518828c2),(65,p 0x1b356a2a5250292722398a2c518828c2)] ?_
  decide +kernel

theorem step66668 : Forces 14 118 12 [1,4,0,0,7,11,3,9,0,10,0,6,2] [] Required := by
  refine priced 10002 [(676,p 0x1b356a2e5250292712930f2c418820c2),(675,p 0xd9ab515292812938d24418820c2),(271,p 0xd96b515252812938b1c318818c2),(135,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step66669 : Forces 14 118 12 [1,4,0,0,7,0,3,9,11,10,0,6,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step150464 : Forces 14 118 14 [1,4,0,0,7,0,3,9,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150465 : Forces 14 118 14 [1,4,13,0,7,0,3,9,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168182 : Forces 14 118 15 [1,4,0,13,7,0,3,9,0,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168183 : Forces 14 118 15 [1,4,14,13,7,0,3,9,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168184 : Forces 14 118 15 [1,4,0,13,7,14,3,9,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step168185 : Forces 14 118 15 [1,4,0,13,7,0,3,9,14,10,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150466 : Forces 14 118 14 [1,4,0,13,7,0,3,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step168182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168183⟩, True.intro⟩, True.intro⟩, step168184⟩, True.intro⟩, True.intro⟩, step168185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150467 : Forces 14 118 14 [1,4,0,0,7,13,3,9,0,10,11,6,2] [] Required := by
  refine priced 10000 [(189,p 0x365250292712930f2c518828c2),(377,p 0x325250292712930f2c518828c2),(189,p 0x325250292712930f2c418820c2),(283,p 0x15252812938b24418820c2),(471,p 0x15252812938b24318818c2)] ?_
  decide +kernel

theorem step150468 : Forces 14 118 14 [1,4,0,0,7,0,3,9,13,10,11,6,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step113229 : Forces 14 118 13 [1,4,0,0,7,0,3,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step150464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150465⟩, step150466⟩, True.intro⟩, step150467⟩, True.intro⟩, True.intro⟩, step150468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66670 : Forces 14 118 12 [1,4,0,0,7,0,3,9,0,10,11,6,2] [] Required := by
  refine advance 6 8 ?_ step113229
  decide +kernel

theorem step35028 : Forces 14 118 11 [1,4,0,0,7,0,3,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step66665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66666⟩, step66667⟩, True.intro⟩, step66668⟩, True.intro⟩, True.intro⟩, step66669⟩, True.intro⟩, step66670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66671 : Forces 14 118 12 [1,4,0,0,7,0,3,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step66672 : Forces 14 118 12 [1,4,11,0,7,0,3,9,0,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step66673 : Forces 14 118 12 [1,4,0,11,7,0,3,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step66674 : Forces 14 118 12 [1,4,0,0,7,11,3,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step150469 : Forces 14 118 14 [1,4,0,0,7,0,3,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step150470 : Forces 14 118 14 [1,4,13,0,7,0,3,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150471 : Forces 14 118 14 [1,4,0,13,7,0,3,9,11,0,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step150472 : Forces 14 118 14 [1,4,0,0,7,13,3,9,11,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step150473 : Forces 14 118 14 [1,4,0,0,7,0,3,9,11,13,10,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step113230 : Forces 14 118 13 [1,4,0,0,7,0,3,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step150469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150470⟩, step150471⟩, True.intro⟩, step150472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66675 : Forces 14 118 12 [1,4,0,0,7,0,3,9,11,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step113230
  decide +kernel

theorem step150474 : Forces 14 118 14 [1,4,0,0,7,0,3,9,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150475 : Forces 14 118 14 [1,4,13,0,7,0,3,9,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step168186 : Forces 14 118 15 [1,4,0,13,7,0,3,9,0,11,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168187 : Forces 14 118 15 [1,4,14,13,7,0,3,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step168188 : Forces 14 118 15 [1,4,0,13,7,14,3,9,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step168189 : Forces 14 118 15 [1,4,0,13,7,0,3,9,14,11,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150476 : Forces 14 118 14 [1,4,0,13,7,0,3,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step168186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168187⟩, True.intro⟩, True.intro⟩, step168188⟩, True.intro⟩, True.intro⟩, step168189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150477 : Forces 14 118 14 [1,4,0,0,7,13,3,9,0,11,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step150478 : Forces 14 118 14 [1,4,0,0,7,0,3,9,13,11,10,6,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step113231 : Forces 14 118 13 [1,4,0,0,7,0,3,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step150474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150475⟩, step150476⟩, True.intro⟩, step150477⟩, True.intro⟩, True.intro⟩, step150478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66676 : Forces 14 118 12 [1,4,0,0,7,0,3,9,0,11,10,6,2] [] Required := by
  refine advance 6 8 ?_ step113231
  decide +kernel

theorem step35029 : Forces 14 118 11 [1,4,0,0,7,0,3,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step66671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66672⟩, step66673⟩, True.intro⟩, step66674⟩, True.intro⟩, True.intro⟩, step66675⟩, step66676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18594 : Forces 14 118 10 [1,4,0,0,7,0,3,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step35023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35024⟩, step35025⟩, True.intro⟩, step35026⟩, True.intro⟩, True.intro⟩, step35027⟩, step35028⟩, step35029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35030 : Forces 14 118 11 [1,4,0,0,7,0,3,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66677 : Forces 14 118 12 [1,4,10,0,7,0,3,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step66678 : Forces 14 118 12 [1,4,10,11,7,0,3,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(376,p 0x6db35492e520e4c83143988),(422,p 0x6db31492a520e4c83143988),(94,p 0x6db2d49264a0e4473143188),(235,p 0x36c94a493250722398a),(141,p 0x36b94a493210722398a),(47,p 0xd94a51321071e318a),(93,p 0xd94a508420398c),(47,p 0xb5ac318c)] ?_
  decide +kernel

theorem step66679 : Forces 14 118 12 [1,4,10,0,7,11,3,0,9,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step66680 : Forces 14 118 12 [1,4,10,0,7,0,3,11,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step113232 : Forces 14 118 13 [1,4,10,0,7,0,3,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113233 : Forces 14 118 13 [1,4,10,12,7,0,3,0,9,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step113234 : Forces 14 118 13 [1,4,10,0,7,12,3,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113235 : Forces 14 118 13 [1,4,10,0,7,0,3,12,9,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step113236 : Forces 14 118 13 [1,4,10,0,7,0,3,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step66681 : Forces 14 118 12 [1,4,10,0,7,0,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step113232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113233⟩, True.intro⟩, step113234⟩, True.intro⟩, step113235⟩, True.intro⟩, True.intro⟩, step113236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113237 : Forces 14 118 13 [1,4,10,0,7,0,3,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step113238 : Forces 14 118 13 [1,4,10,12,7,0,3,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step113239 : Forces 14 118 13 [1,4,10,0,7,12,3,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step113240 : Forces 14 118 13 [1,4,10,0,7,0,3,12,9,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step150479 : Forces 14 118 14 [1,4,10,0,7,0,3,0,9,12,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step150480 : Forces 14 118 14 [1,4,10,13,7,0,3,0,9,12,11,6,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step150481 : Forces 14 118 14 [1,4,10,0,7,13,3,0,9,12,11,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step150482 : Forces 14 118 14 [1,4,10,0,7,0,3,13,9,12,11,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x4c831468a41852082902),(526,p 0x3c63142108)] ?_
  decide +kernel

theorem step113241 : Forces 14 118 13 [1,4,10,0,7,0,3,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step150479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150480⟩, True.intro⟩, step150481⟩, True.intro⟩, step150482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66682 : Forces 14 118 12 [1,4,10,0,7,0,3,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step113237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113238⟩, True.intro⟩, step113239⟩, True.intro⟩, step113240⟩, True.intro⟩, step113241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35031 : Forces 14 118 11 [1,4,10,0,7,0,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step66677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66678⟩, True.intro⟩, step66679⟩, True.intro⟩, step66680⟩, True.intro⟩, step66681⟩, step66682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35032 : Forces 14 118 11 [1,4,0,10,7,0,3,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6db35492a520e4c831439882c518828c2),(555,p 0x6db2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step35033 : Forces 14 118 11 [1,4,0,0,7,10,3,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x6db35492a520e250610828f2c518828c2),(834,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step66683 : Forces 14 118 12 [1,4,0,0,7,0,3,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step113242 : Forces 14 118 13 [1,4,11,0,7,0,3,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step113243 : Forces 14 118 13 [1,4,11,12,7,0,3,10,9,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step113244 : Forces 14 118 13 [1,4,11,0,7,12,3,10,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step113245 : Forces 14 118 13 [1,4,11,0,7,0,3,10,9,12,0,6,2] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad24c931478a41852082902),(2,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x365ad43c73142908)] ?_
  decide +kernel

theorem step113246 : Forces 14 118 13 [1,4,11,0,7,0,3,10,9,0,12,6,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4873182908)] ?_
  decide +kernel

theorem step66684 : Forces 14 118 12 [1,4,11,0,7,0,3,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step113242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113243⟩, True.intro⟩, step113244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113245⟩, step113246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66685 : Forces 14 118 12 [1,4,0,11,7,0,3,10,9,0,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x36d9aa48b5205a8e4c831439882c518828c2),(833,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step66686 : Forces 14 118 12 [1,4,0,0,7,11,3,10,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step66687 : Forces 14 118 12 [1,4,0,0,7,0,3,10,9,11,0,6,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step66688 : Forces 14 118 12 [1,4,0,0,7,0,3,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step35034 : Forces 14 118 11 [1,4,0,0,7,0,3,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step66683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66684⟩, step66685⟩, True.intro⟩, step66686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66687⟩, step66688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35035 : Forces 14 118 11 [1,4,0,0,7,0,3,0,9,10,0,6,2] [] Required := by
  refine priced 5001 [(484,p 0x6cd5a86ad254a41c990628f2c518828c2),(161,p 0x365ad44c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step66689 : Forces 14 118 12 [1,4,0,0,7,0,3,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66690 : Forces 14 118 12 [1,4,11,0,7,0,3,0,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step66691 : Forces 14 118 12 [1,4,0,11,7,0,3,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step66692 : Forces 14 118 12 [1,4,0,0,7,11,3,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step113247 : Forces 14 118 13 [1,4,0,0,7,0,3,11,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step113248 : Forces 14 118 13 [1,4,12,0,7,0,3,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step150483 : Forces 14 118 14 [1,4,0,12,7,0,3,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step150484 : Forces 14 118 14 [1,4,13,12,7,0,3,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150485 : Forces 14 118 14 [1,4,0,12,7,13,3,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step150486 : Forces 14 118 14 [1,4,0,12,7,0,3,11,9,13,10,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step113249 : Forces 14 118 13 [1,4,0,12,7,0,3,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step150483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150484⟩, True.intro⟩, True.intro⟩, step150485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113250 : Forces 14 118 13 [1,4,0,0,7,12,3,11,9,0,10,6,2] [] Required := by
  refine priced 10004 [(250,p 0x366a922d4814a38f34518828c2),(313,p 0x366a922d4814a38f2c518828c2),(250,p 0x1b354914a40f2c518828c2),(187,p 0xd94a48b1c318818c2),(625,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step113251 : Forces 14 118 13 [1,4,0,0,7,0,3,11,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step66693 : Forces 14 118 12 [1,4,0,0,7,0,3,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step113247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113248⟩, step113249⟩, True.intro⟩, step113250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66694 : Forces 14 118 12 [1,4,0,0,7,0,3,0,9,11,10,6,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c990628f2c518828c2),(357,p 0x4c941c88e628b24418820c2),(358,p 0x4c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step35036 : Forces 14 118 11 [1,4,0,0,7,0,3,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step66689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66690⟩, step66691⟩, True.intro⟩, step66692⟩, True.intro⟩, step66693⟩, True.intro⟩, step66694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18595 : Forces 14 118 10 [1,4,0,0,7,0,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step35030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35031⟩, step35032⟩, True.intro⟩, step35033⟩, True.intro⟩, step35034⟩, True.intro⟩, step35035⟩, step35036⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

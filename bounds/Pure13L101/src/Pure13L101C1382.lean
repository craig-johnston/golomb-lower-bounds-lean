import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39413 : Forces 13 101 9 [1,5,0,0,0,4,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step143015 : Forces 13 101 11 [1,5,8,0,0,4,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step220988 : Forces 13 101 12 [1,5,8,10,0,4,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step220989 : Forces 13 101 12 [1,5,8,10,11,4,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step220990 : Forces 13 101 12 [1,5,8,10,0,4,11,3,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step220991 : Forces 13 101 12 [1,5,8,10,0,4,0,3,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step220992 : Forces 13 101 12 [1,5,8,10,0,4,0,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step143016 : Forces 13 101 11 [1,5,8,10,0,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step220988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220989⟩, True.intro⟩, step220990⟩, True.intro⟩, step220991⟩, step220992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143017 : Forces 13 101 11 [1,5,8,0,10,4,0,3,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step143018 : Forces 13 101 11 [1,5,8,0,0,4,10,3,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step143019 : Forces 13 101 11 [1,5,8,0,0,4,0,3,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step220993 : Forces 13 101 12 [1,5,8,0,0,4,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step220994 : Forces 13 101 12 [1,5,8,11,0,4,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step314276 : Forces 13 101 13 [1,5,8,0,11,4,0,3,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step314277 : Forces 13 101 13 [1,5,8,12,11,4,0,3,0,10,7,2] [] Required := by
  refine priced 16 [(1,p 0x3262504c939841ca),(2,p 0x1525282241cc)] ?_
  decide +kernel

theorem step314278 : Forces 13 101 13 [1,5,8,0,11,4,12,3,0,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step314279 : Forces 13 101 13 [1,5,8,0,11,4,0,3,12,10,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step220995 : Forces 13 101 12 [1,5,8,0,11,4,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step314276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314277⟩, True.intro⟩, True.intro⟩, step314278⟩, True.intro⟩, step314279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220996 : Forces 13 101 12 [1,5,8,0,0,4,11,3,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step220997 : Forces 13 101 12 [1,5,8,0,0,4,0,3,11,10,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step143020 : Forces 13 101 11 [1,5,8,0,0,4,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step220993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220994⟩, step220995⟩, True.intro⟩, step220996⟩, True.intro⟩, step220997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82228 : Forces 13 101 10 [1,5,8,0,0,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step143015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143016⟩, step143017⟩, True.intro⟩, step143018⟩, True.intro⟩, step143019⟩, step143020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39414 : Forces 13 101 9 [1,5,8,0,0,4,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step82228
  decide +kernel

theorem step143021 : Forces 13 101 11 [1,5,0,8,0,4,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220998 : Forces 13 101 12 [1,5,10,8,0,4,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step220999 : Forces 13 101 12 [1,5,10,8,11,4,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step221000 : Forces 13 101 12 [1,5,10,8,0,4,11,3,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step314280 : Forces 13 101 13 [1,5,10,8,0,4,0,3,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314281 : Forces 13 101 13 [1,5,10,8,12,4,0,3,11,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step314282 : Forces 13 101 13 [1,5,10,8,0,4,12,3,11,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step314283 : Forces 13 101 13 [1,5,10,8,0,4,0,3,11,12,7,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step221001 : Forces 13 101 12 [1,5,10,8,0,4,0,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step314280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314281⟩, True.intro⟩, step314282⟩, True.intro⟩, True.intro⟩, step314283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221002 : Forces 13 101 12 [1,5,10,8,0,4,0,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step143022 : Forces 13 101 11 [1,5,10,8,0,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step220998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220999⟩, True.intro⟩, step221000⟩, True.intro⟩, step221001⟩, step221002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221003 : Forces 13 101 12 [1,5,0,8,10,4,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221004 : Forces 13 101 12 [1,5,11,8,10,4,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221005 : Forces 13 101 12 [1,5,0,8,10,4,11,3,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step221006 : Forces 13 101 12 [1,5,0,8,10,4,0,3,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step221007 : Forces 13 101 12 [1,5,0,8,10,4,0,3,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step143023 : Forces 13 101 11 [1,5,0,8,10,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step221003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221005⟩, True.intro⟩, step221006⟩, step221007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221008 : Forces 13 101 12 [1,5,0,8,0,4,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step221009 : Forces 13 101 12 [1,5,11,8,0,4,10,3,0,0,7,2] [] Required := by
  refine collision 0 3 5 8 17 ?_
  decide +kernel

theorem step314284 : Forces 13 101 13 [1,5,0,8,11,4,10,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step314285 : Forces 13 101 13 [1,5,12,8,11,4,10,3,0,0,7,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step314286 : Forces 13 101 13 [1,5,0,8,11,4,10,3,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step314287 : Forces 13 101 13 [1,5,0,8,11,4,10,3,0,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step221010 : Forces 13 101 12 [1,5,0,8,11,4,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step314284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314286⟩, step314287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221011 : Forces 13 101 12 [1,5,0,8,0,4,10,3,11,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step314288 : Forces 13 101 13 [1,5,0,8,0,4,10,3,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314289 : Forces 13 101 13 [1,5,12,8,0,4,10,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step314290 : Forces 13 101 13 [1,5,0,8,12,4,10,3,0,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step314291 : Forces 13 101 13 [1,5,0,8,0,4,10,3,12,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step221012 : Forces 13 101 12 [1,5,0,8,0,4,10,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step314288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314289⟩, True.intro⟩, step314290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143024 : Forces 13 101 11 [1,5,0,8,0,4,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step221008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221009⟩, True.intro⟩, step221010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221011⟩, step221012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221013 : Forces 13 101 12 [1,5,0,8,0,4,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314292 : Forces 13 101 13 [1,5,11,8,0,4,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314293 : Forces 13 101 13 [1,5,11,8,12,4,0,3,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step314294 : Forces 13 101 13 [1,5,11,8,0,4,12,3,10,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step314295 : Forces 13 101 13 [1,5,11,8,0,4,0,3,10,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step221014 : Forces 13 101 12 [1,5,11,8,0,4,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step314292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314293⟩, True.intro⟩, step314294⟩, True.intro⟩, True.intro⟩, step314295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314296 : Forces 13 101 13 [1,5,0,8,11,4,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step314297 : Forces 13 101 13 [1,5,12,8,11,4,0,3,10,0,7,2] [] Required := by
  refine priced 10003 [(513,p 0x64c524629054939849ca),(513,p 0x64c52462904c939841ca),(256,p 0x294a2239cc)] ?_
  decide +kernel

theorem step314298 : Forces 13 101 13 [1,5,0,8,11,4,12,3,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step314299 : Forces 13 101 13 [1,5,0,8,11,4,0,3,10,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step221015 : Forces 13 101 12 [1,5,0,8,11,4,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step314296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314298⟩, True.intro⟩, True.intro⟩, step314299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314300 : Forces 13 101 13 [1,5,0,8,0,4,11,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314301 : Forces 13 101 13 [1,5,12,8,0,4,11,3,10,0,7,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step314302 : Forces 13 101 13 [1,5,0,8,12,4,11,3,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step314303 : Forces 13 101 13 [1,5,0,8,0,4,11,3,10,12,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step221016 : Forces 13 101 12 [1,5,0,8,0,4,11,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step314300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314301⟩, True.intro⟩, step314302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314304 : Forces 13 101 13 [1,5,0,8,0,4,0,3,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314305 : Forces 13 101 13 [1,5,12,8,0,4,0,3,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step314306 : Forces 13 101 13 [1,5,0,8,12,4,0,3,10,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step314307 : Forces 13 101 13 [1,5,0,8,0,4,12,3,10,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step221017 : Forces 13 101 12 [1,5,0,8,0,4,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step314304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314305⟩, True.intro⟩, step314306⟩, True.intro⟩, step314307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143025 : Forces 13 101 11 [1,5,0,8,0,4,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step221013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221014⟩, True.intro⟩, step221015⟩, True.intro⟩, step221016⟩, True.intro⟩, True.intro⟩, step221017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221018 : Forces 13 101 12 [1,5,0,8,0,4,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221019 : Forces 13 101 12 [1,5,11,8,0,4,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step221020 : Forces 13 101 12 [1,5,0,8,11,4,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step314308 : Forces 13 101 13 [1,5,0,8,0,4,11,3,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314309 : Forces 13 101 13 [1,5,12,8,0,4,11,3,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step384761 : Forces 13 101 14 [1,5,0,8,12,4,11,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384762 : Forces 13 101 14 [1,5,13,8,12,4,11,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384763 : Forces 13 101 14 [1,5,0,8,12,4,11,3,13,10,7,2] [] Required := by
  refine collision 4 8 8 11 30 ?_
  decide +kernel

theorem step314310 : Forces 13 101 13 [1,5,0,8,12,4,11,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step384761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314311 : Forces 13 101 13 [1,5,0,8,0,4,11,3,12,10,7,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step221021 : Forces 13 101 12 [1,5,0,8,0,4,11,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step314308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314309⟩, True.intro⟩, step314310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314312 : Forces 13 101 13 [1,5,0,8,0,4,0,3,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314313 : Forces 13 101 13 [1,5,12,8,0,4,0,3,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step314314 : Forces 13 101 13 [1,5,0,8,12,4,0,3,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step314315 : Forces 13 101 13 [1,5,0,8,0,4,12,3,11,10,7,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step221022 : Forces 13 101 12 [1,5,0,8,0,4,0,3,11,10,7,2] [] Required := by
  refine splitGap ?_ step314312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314313⟩, True.intro⟩, step314314⟩, True.intro⟩, step314315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143026 : Forces 13 101 11 [1,5,0,8,0,4,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step221018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221019⟩, True.intro⟩, step221020⟩, True.intro⟩, step221021⟩, True.intro⟩, step221022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82229 : Forces 13 101 10 [1,5,0,8,0,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step143021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143022⟩, True.intro⟩, step143023⟩, True.intro⟩, step143024⟩, True.intro⟩, step143025⟩, step143026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39415 : Forces 13 101 9 [1,5,0,8,0,4,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step82229
  decide +kernel

theorem step143027 : Forces 13 101 11 [1,5,0,0,8,4,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step221023 : Forces 13 101 12 [1,5,10,0,8,4,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221024 : Forces 13 101 12 [1,5,10,11,8,4,0,3,0,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730939441c8),(454,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step221025 : Forces 13 101 12 [1,5,10,0,8,4,11,3,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step384764 : Forces 13 101 14 [1,5,10,0,8,4,0,3,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step384765 : Forces 13 101 14 [1,5,10,13,8,4,0,3,11,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step384766 : Forces 13 101 14 [1,5,10,0,8,4,13,3,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step450100 : Forces 13 101 18 [1,5,10,0,8,4,0,3,11,13,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450101 : Forces 13 101 18 [1,5,10,17,8,4,0,3,11,13,7,2] [] Required := by
  refine collision 0 4 8 12 33 ?_
  decide +kernel

theorem step450102 : Forces 13 101 18 [1,5,10,0,8,4,17,3,11,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step447745 : Forces 13 101 17 [1,5,10,0,8,4,0,3,11,13,7,2] [] Required := by
  refine splitGap ?_ step450100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450101⟩, True.intro⟩, True.intro⟩, step450102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440339 : Forces 13 101 16 [1,5,10,0,8,4,0,3,11,13,7,2] [] Required := by
  refine advance 0 3 ?_ step447745
  decide +kernel

theorem step422430 : Forces 13 101 15 [1,5,10,0,8,4,0,3,11,13,7,2] [] Required := by
  refine advance 1 3 ?_ step440339
  decide +kernel

theorem step384767 : Forces 13 101 14 [1,5,10,0,8,4,0,3,11,13,7,2] [] Required := by
  refine advance 7 9 ?_ step422430
  decide +kernel

theorem step314316 : Forces 13 101 13 [1,5,10,0,8,4,0,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step384764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384765⟩, True.intro⟩, True.intro⟩, step384766⟩, True.intro⟩, True.intro⟩, step384767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221026 : Forces 13 101 12 [1,5,10,0,8,4,0,3,11,0,7,2] [] Required := by
  refine advance 4 6 ?_ step314316
  decide +kernel

theorem step384768 : Forces 13 101 14 [1,5,10,0,8,4,0,3,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step384769 : Forces 13 101 14 [1,5,10,13,8,4,0,3,0,11,7,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c8)] ?_
  decide +kernel

theorem step384770 : Forces 13 101 14 [1,5,10,0,8,4,13,3,0,11,7,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step384771 : Forces 13 101 14 [1,5,10,0,8,4,0,3,13,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step314317 : Forces 13 101 13 [1,5,10,0,8,4,0,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step384768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384769⟩, True.intro⟩, True.intro⟩, step384770⟩, True.intro⟩, step384771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221027 : Forces 13 101 12 [1,5,10,0,8,4,0,3,0,11,7,2] [] Required := by
  refine advance 4 6 ?_ step314317
  decide +kernel

theorem step143028 : Forces 13 101 11 [1,5,10,0,8,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step221023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221024⟩, True.intro⟩, True.intro⟩, step221025⟩, True.intro⟩, step221026⟩, step221027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143029 : Forces 13 101 11 [1,5,0,10,8,4,0,3,0,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step143030 : Forces 13 101 11 [1,5,0,0,8,4,10,3,0,0,7,2] [] Required := by
  refine priced 9996 [(185,p 0x1964c4a0624e31261892954c818840c2),(185,p 0x1964c4a0624e292614929344618830c2),(1297,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step221028 : Forces 13 101 12 [1,5,0,0,8,4,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step422431 : Forces 13 101 15 [1,5,11,0,8,4,0,3,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422432 : Forces 13 101 15 [1,5,11,14,8,4,0,3,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step422433 : Forces 13 101 15 [1,5,11,0,8,4,14,3,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step440340 : Forces 13 101 16 [1,5,11,0,8,4,0,3,10,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step440341 : Forces 13 101 16 [1,5,11,15,8,4,0,3,10,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step440342 : Forces 13 101 16 [1,5,11,0,8,4,15,3,10,14,7,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step422434 : Forces 13 101 15 [1,5,11,0,8,4,0,3,10,14,7,2] [] Required := by
  refine splitGap ?_ step440340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440341⟩, True.intro⟩, True.intro⟩, step440342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384772 : Forces 13 101 14 [1,5,11,0,8,4,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step422431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422432⟩, True.intro⟩, True.intro⟩, step422433⟩, True.intro⟩, True.intro⟩, step422434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314318 : Forces 13 101 13 [1,5,11,0,8,4,0,3,10,0,7,2] [] Required := by
  refine advance 7 9 ?_ step384772
  decide +kernel

theorem step221029 : Forces 13 101 12 [1,5,11,0,8,4,0,3,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step314318
  decide +kernel

theorem step221030 : Forces 13 101 12 [1,5,0,11,8,4,0,3,10,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a94730939441c834618830c2),(769,p 0xa52818c6),(770,p 0x5294)] ?_
  decide +kernel

theorem step221031 : Forces 13 101 12 [1,5,0,0,8,4,11,3,10,0,7,2] [] Required := by
  refine priced 9998 [(143,p 0xc98a48c520628e314614a29134618830c2),(571,p 0x64c5246290294714a31134618830c2),(1429,p 0xa52818c6)] ?_
  decide +kernel

theorem step422435 : Forces 13 101 15 [1,5,0,0,8,4,0,3,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step422436 : Forces 13 101 15 [1,5,14,0,8,4,0,3,10,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step440343 : Forces 13 101 16 [1,5,0,14,8,4,0,3,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step440344 : Forces 13 101 16 [1,5,15,14,8,4,0,3,10,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step440345 : Forces 13 101 16 [1,5,0,14,8,4,15,3,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step422437 : Forces 13 101 15 [1,5,0,14,8,4,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step440343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422438 : Forces 13 101 15 [1,5,0,0,8,4,14,3,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step384773 : Forces 13 101 14 [1,5,0,0,8,4,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step422435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422436⟩, step422437⟩, True.intro⟩, True.intro⟩, step422438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314319 : Forces 13 101 13 [1,5,0,0,8,4,0,3,10,11,7,2] [] Required := by
  refine advance 7 9 ?_ step384773
  decide +kernel

theorem step221032 : Forces 13 101 12 [1,5,0,0,8,4,0,3,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step314319
  decide +kernel

theorem step143031 : Forces 13 101 11 [1,5,0,0,8,4,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step221028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221029⟩, step221030⟩, True.intro⟩, True.intro⟩, step221031⟩, True.intro⟩, True.intro⟩, step221032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221033 : Forces 13 101 12 [1,5,0,0,8,4,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step221034 : Forces 13 101 12 [1,5,11,0,8,4,0,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step221035 : Forces 13 101 12 [1,5,0,11,8,4,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step221036 : Forces 13 101 12 [1,5,0,0,8,4,11,3,0,10,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(1667,p 0x4c94a02908)] ?_
  decide +kernel

theorem step384774 : Forces 13 101 14 [1,5,0,0,8,4,0,3,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step384775 : Forces 13 101 14 [1,5,13,0,8,4,0,3,11,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384776 : Forces 13 101 14 [1,5,0,13,8,4,0,3,11,10,7,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step384777 : Forces 13 101 14 [1,5,0,0,8,4,13,3,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step314320 : Forces 13 101 13 [1,5,0,0,8,4,0,3,11,10,7,2] [] Required := by
  refine splitGap ?_ step384774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384775⟩, step384776⟩, True.intro⟩, True.intro⟩, step384777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221037 : Forces 13 101 12 [1,5,0,0,8,4,0,3,11,10,7,2] [] Required := by
  refine advance 4 6 ?_ step314320
  decide +kernel

theorem step143032 : Forces 13 101 11 [1,5,0,0,8,4,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step221033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221034⟩, step221035⟩, True.intro⟩, True.intro⟩, step221036⟩, True.intro⟩, step221037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82230 : Forces 13 101 10 [1,5,0,0,8,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step143027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143028⟩, step143029⟩, True.intro⟩, True.intro⟩, step143030⟩, True.intro⟩, step143031⟩, step143032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39416 : Forces 13 101 9 [1,5,0,0,8,4,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step82230
  decide +kernel

theorem step143033 : Forces 13 101 11 [1,5,0,0,0,4,8,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step143034 : Forces 13 101 11 [1,5,10,0,0,4,8,3,0,0,7,2] [] Required := by
  refine collision 1 3 5 8 15 ?_
  decide +kernel

theorem step384778 : Forces 13 101 14 [1,5,0,10,0,4,8,3,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step384779 : Forces 13 101 14 [1,5,13,10,0,4,8,3,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x154c94a0314a)] ?_
  decide +kernel

theorem step384780 : Forces 13 101 14 [1,5,0,10,13,4,8,3,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step384781 : Forces 13 101 14 [1,5,0,10,0,4,8,3,13,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x325a92294822314824418820c2)] ?_
  decide +kernel

theorem step422439 : Forces 13 101 15 [1,5,0,10,0,4,8,3,0,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422440 : Forces 13 101 15 [1,5,14,10,0,4,8,3,0,13,7,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step447746 : Forces 13 101 17 [1,5,0,10,14,4,8,3,0,13,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447747 : Forces 13 101 17 [1,5,16,10,14,4,8,3,0,13,7,2] [] Required := by
  refine collision 0 3 9 12 22 ?_
  decide +kernel

theorem step447748 : Forces 13 101 17 [1,5,0,10,14,4,8,3,16,13,7,2] [] Required := by
  refine collision 3 7 8 11 36 ?_
  decide +kernel

theorem step440346 : Forces 13 101 16 [1,5,0,10,14,4,8,3,0,13,7,2] [] Required := by
  refine splitGap ?_ step447746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422441 : Forces 13 101 15 [1,5,0,10,14,4,8,3,0,13,7,2] [] Required := by
  refine advance 5 8 ?_ step440346
  decide +kernel

theorem step422442 : Forces 13 101 15 [1,5,0,10,0,4,8,3,14,13,7,2] [] Required := by
  refine priced 9 [(1,p 0x22394824418820c2),(1,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step384782 : Forces 13 101 14 [1,5,0,10,0,4,8,3,0,13,7,2] [] Required := by
  refine splitGap ?_ step422439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422440⟩, True.intro⟩, step422441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314321 : Forces 13 101 13 [1,5,0,10,0,4,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step384778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384779⟩, True.intro⟩, step384780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384781⟩, step384782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221038 : Forces 13 101 12 [1,5,0,10,0,4,8,3,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step314321
  decide +kernel

theorem step143035 : Forces 13 101 11 [1,5,0,10,0,4,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step221038
  decide +kernel

theorem step143036 : Forces 13 101 11 [1,5,0,0,10,4,8,3,0,0,7,2] [] Required := by
  refine priced 9996 [(185,p 0x1964c4a0624e31261892954c818840c2),(185,p 0x1964c4a0624e292614929344618830c2),(1297,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step143037 : Forces 13 101 11 [1,5,0,0,0,4,8,3,10,0,7,2] [] Required := by
  refine priced 10002 [(333,p 0xc98a48c520528e44d24418820c2),(1334,p 0x64a524529044d24418820c2)] ?_
  decide +kernel

theorem step143038 : Forces 13 101 11 [1,5,0,0,0,4,8,3,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x264a5034b1c318818c2),(1,p 0x4c94a059218c6)] ?_
  decide +kernel

theorem step82231 : Forces 13 101 10 [1,5,0,0,0,4,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step143033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143034⟩, step143035⟩, step143036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143037⟩, step143038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39417 : Forces 13 101 9 [1,5,0,0,0,4,8,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step82231
  decide +kernel

theorem step143039 : Forces 13 101 11 [1,5,0,0,0,4,0,3,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step314322 : Forces 13 101 13 [1,5,10,0,0,4,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step384783 : Forces 13 101 14 [1,5,10,12,0,4,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422443 : Forces 13 101 15 [1,5,10,12,13,4,0,3,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422444 : Forces 13 101 15 [1,5,10,12,13,4,14,3,8,0,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step422445 : Forces 13 101 15 [1,5,10,12,13,4,0,3,8,14,7,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step384784 : Forces 13 101 14 [1,5,10,12,13,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step422443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422444⟩, True.intro⟩, True.intro⟩, step422445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384785 : Forces 13 101 14 [1,5,10,12,0,4,13,3,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step384786 : Forces 13 101 14 [1,5,10,12,0,4,0,3,8,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step314323 : Forces 13 101 13 [1,5,10,12,0,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step384783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384784⟩, True.intro⟩, step384785⟩, True.intro⟩, True.intro⟩, step384786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314324 : Forces 13 101 13 [1,5,10,0,12,4,0,3,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step314325 : Forces 13 101 13 [1,5,10,0,0,4,12,3,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step314326 : Forces 13 101 13 [1,5,10,0,0,4,0,3,8,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step221039 : Forces 13 101 12 [1,5,10,0,0,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step314322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314323⟩, step314324⟩, True.intro⟩, step314325⟩, True.intro⟩, True.intro⟩, step314326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143040 : Forces 13 101 11 [1,5,10,0,0,4,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step221039
  decide +kernel

theorem step314327 : Forces 13 101 13 [1,5,0,10,0,4,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step384787 : Forces 13 101 14 [1,5,12,10,0,4,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step384788 : Forces 13 101 14 [1,5,12,10,13,4,0,3,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step384789 : Forces 13 101 14 [1,5,12,10,0,4,13,3,8,0,7,2] [] Required := by
  refine collision 0 4 5 9 28 ?_
  decide +kernel

theorem step384790 : Forces 13 101 14 [1,5,12,10,0,4,0,3,8,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step314328 : Forces 13 101 13 [1,5,12,10,0,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step384787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384788⟩, True.intro⟩, step384789⟩, True.intro⟩, True.intro⟩, step384790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384791 : Forces 13 101 14 [1,5,0,10,12,4,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422446 : Forces 13 101 15 [1,5,13,10,12,4,0,3,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422447 : Forces 13 101 15 [1,5,13,10,12,4,14,3,8,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step422448 : Forces 13 101 15 [1,5,13,10,12,4,0,3,8,14,7,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step384792 : Forces 13 101 14 [1,5,13,10,12,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step422446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422447⟩, True.intro⟩, True.intro⟩, step422448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384793 : Forces 13 101 14 [1,5,0,10,12,4,13,3,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step384794 : Forces 13 101 14 [1,5,0,10,12,4,0,3,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step314329 : Forces 13 101 13 [1,5,0,10,12,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step384791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384793⟩, True.intro⟩, True.intro⟩, step384794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384795 : Forces 13 101 14 [1,5,0,10,0,4,12,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384796 : Forces 13 101 14 [1,5,13,10,0,4,12,3,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step384797 : Forces 13 101 14 [1,5,0,10,13,4,12,3,8,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step384798 : Forces 13 101 14 [1,5,0,10,0,4,12,3,8,13,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step314330 : Forces 13 101 13 [1,5,0,10,0,4,12,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step384795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384796⟩, True.intro⟩, step384797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314331 : Forces 13 101 13 [1,5,0,10,0,4,0,3,8,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step221040 : Forces 13 101 12 [1,5,0,10,0,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step314327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314328⟩, True.intro⟩, step314329⟩, True.intro⟩, step314330⟩, True.intro⟩, True.intro⟩, step314331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143041 : Forces 13 101 11 [1,5,0,10,0,4,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step221040
  decide +kernel

theorem step314332 : Forces 13 101 13 [1,5,0,0,10,4,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step384799 : Forces 13 101 14 [1,5,12,0,10,4,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440347 : Forces 13 101 16 [1,5,12,13,10,4,0,3,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step440348 : Forces 13 101 16 [1,5,12,13,10,4,15,3,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step440349 : Forces 13 101 16 [1,5,12,13,10,4,0,3,8,15,7,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step422449 : Forces 13 101 15 [1,5,12,13,10,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step440347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440348⟩, True.intro⟩, True.intro⟩, step440349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384800 : Forces 13 101 14 [1,5,12,13,10,4,0,3,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step422449
  decide +kernel

theorem step384801 : Forces 13 101 14 [1,5,12,0,10,4,13,3,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step384802 : Forces 13 101 14 [1,5,12,0,10,4,0,3,8,13,7,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step314333 : Forces 13 101 13 [1,5,12,0,10,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step384799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384800⟩, True.intro⟩, True.intro⟩, step384801⟩, True.intro⟩, True.intro⟩, step384802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384803 : Forces 13 101 14 [1,5,0,12,10,4,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step384804 : Forces 13 101 14 [1,5,13,12,10,4,0,3,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step384805 : Forces 13 101 14 [1,5,0,12,10,4,13,3,8,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x64c524629034618830c2),(833,p 0x64c524629034418820c2)] ?_
  decide +kernel

theorem step384806 : Forces 13 101 14 [1,5,0,12,10,4,0,3,8,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step314334 : Forces 13 101 13 [1,5,0,12,10,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step384803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384805⟩, True.intro⟩, True.intro⟩, step384806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314335 : Forces 13 101 13 [1,5,0,0,10,4,12,3,8,0,7,2] [] Required := by
  refine priced 9997 [(370,p 0x64c5246290294714a31134618830c2),(1111,p 0x19294914a40d24318818c2),(371,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step314336 : Forces 13 101 13 [1,5,0,0,10,4,0,3,8,12,7,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c418820c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step221041 : Forces 13 101 12 [1,5,0,0,10,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step314332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314333⟩, step314334⟩, True.intro⟩, True.intro⟩, step314335⟩, True.intro⟩, True.intro⟩, step314336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143042 : Forces 13 101 11 [1,5,0,0,10,4,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step221041
  decide +kernel

theorem step143043 : Forces 13 101 11 [1,5,0,0,0,4,10,3,8,0,7,2] [] Required := by
  refine priced 10002 [(333,p 0xc98a48c520528e44d24418820c2),(1334,p 0x64a524529044d24418820c2)] ?_
  decide +kernel

theorem step143044 : Forces 13 101 11 [1,5,0,0,0,4,0,3,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step82232 : Forces 13 101 10 [1,5,0,0,0,4,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step143039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143040⟩, step143041⟩, step143042⟩, True.intro⟩, step143043⟩, True.intro⟩, True.intro⟩, step143044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39418 : Forces 13 101 9 [1,5,0,0,0,4,0,3,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step82232
  decide +kernel

theorem step143045 : Forces 13 101 11 [1,5,0,0,0,4,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step143046 : Forces 13 101 11 [1,5,10,0,0,4,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step221042 : Forces 13 101 12 [1,5,0,10,0,4,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221043 : Forces 13 101 12 [1,5,11,10,0,4,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step221044 : Forces 13 101 12 [1,5,0,10,11,4,0,3,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step221045 : Forces 13 101 12 [1,5,0,10,0,4,11,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step221046 : Forces 13 101 12 [1,5,0,10,0,4,0,3,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step143047 : Forces 13 101 11 [1,5,0,10,0,4,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step221042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221043⟩, True.intro⟩, step221044⟩, True.intro⟩, step221045⟩, True.intro⟩, step221046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221047 : Forces 13 101 12 [1,5,0,0,10,4,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step221048 : Forces 13 101 12 [1,5,11,0,10,4,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step314337 : Forces 13 101 13 [1,5,0,11,10,4,0,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step314338 : Forces 13 101 13 [1,5,12,11,10,4,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step314339 : Forces 13 101 13 [1,5,0,11,10,4,12,3,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step314340 : Forces 13 101 13 [1,5,0,11,10,4,0,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221049 : Forces 13 101 12 [1,5,0,11,10,4,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step314337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314339⟩, True.intro⟩, step314340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221050 : Forces 13 101 12 [1,5,0,0,10,4,11,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step221051 : Forces 13 101 12 [1,5,0,0,10,4,0,3,11,8,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step143048 : Forces 13 101 11 [1,5,0,0,10,4,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step221047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221048⟩, step221049⟩, True.intro⟩, True.intro⟩, step221050⟩, True.intro⟩, step221051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143049 : Forces 13 101 11 [1,5,0,0,0,4,10,3,0,8,7,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step143050 : Forces 13 101 11 [1,5,0,0,0,4,0,3,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step82233 : Forces 13 101 10 [1,5,0,0,0,4,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step143045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143046⟩, step143047⟩, step143048⟩, True.intro⟩, step143049⟩, True.intro⟩, step143050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39419 : Forces 13 101 9 [1,5,0,0,0,4,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step82233
  decide +kernel

theorem step17721 : Forces 13 101 8 [1,5,0,0,0,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step39413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39414⟩, step39415⟩, step39416⟩, True.intro⟩, step39417⟩, True.intro⟩, step39418⟩, step39419⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
